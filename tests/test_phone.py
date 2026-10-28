"""Phone access: the QR code, pairing with the laptop's code, and what a paired phone may do."""

import json
import os
import tempfile
import time
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from unittest import mock

from objectiva import phone, web


class QR(unittest.TestCase):
    def test_sizes_and_finders(self):
        for text, n in (("hi", 21), ("http://192.168.1.23:8766/", 25), ("http://192.168.100.200:8766/", 29), ("y" * 100, 41)):
            g = phone.qr_matrix(text)
            self.assertEqual(len(g), n)
            for cx, cy in ((3, 3), (n - 4, 3), (3, n - 4)):  # the three corner squares: dark ring, light ring, dark middle
                self.assertTrue(g[cy - 3][cx] and not g[cy - 2][cx] and g[cy][cx])
            self.assertTrue(g[n - 8][8])  # the always-dark module
        with self.assertRaises(ValueError):
            phone.qr_matrix("z" * 200)

    def test_reed_solomon(self):
        # the worked example in the QR standard (version 1-M, "01234567")
        data = [0x10, 0x20, 0x0C, 0x56, 0x61, 0x80, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11]
        self.assertEqual(phone._rs_remainder(data, phone._rs_divisor(10)),
                         [0xA5, 0x24, 0xD4, 0xC1, 0xED, 0x36, 0xC7, 0x87, 0x2C, 0x55])

    def test_svg(self):
        svg = phone.qr_svg("http://10.0.0.2:8766/")
        self.assertTrue(svg.startswith("<svg") and 'fill="#fff"' in svg)


class Home(unittest.TestCase):
    def setUp(self):
        self.home = tempfile.TemporaryDirectory()
        self.env = mock.patch.dict(os.environ, {"APPDATA": self.home.name})
        self.env.start()
        phone.new_code()

    def tearDown(self):
        self.env.stop()
        self.home.cleanup()


class Pairing(Home):
    def test_right_code_pairs_once(self):
        self.assertFalse(phone.load()["on"])
        key = phone.pair(phone.code(), "Pixel")
        self.assertTrue(phone.known(key))
        self.assertFalse(phone.known("guess"))
        self.assertNotIn(key, phone.settings_file().read_text())  # only its hash is kept
        with self.assertRaises(ValueError):
            phone.pair("000000", "Again")  # the code is used up
        self.assertEqual([p["name"] for p in phone.load()["phones"]], ["Pixel"])

    def test_wrong_codes_replace_it(self):
        first = phone.code()
        wrong = f"{(int(first) + 1) % 10 ** 6:06d}"
        for _ in range(phone.TRIES):
            with self.assertRaises(ValueError):
                phone.pair(wrong, "x")
        self.assertNotEqual(phone.code(), first)

    def test_forget(self):
        a = phone.pair(phone.code(), "A")
        b = phone.pair(phone.code(), "B")
        phone.forget(phone.load()["phones"][0]["id"])
        self.assertFalse(phone.known(a))
        self.assertTrue(phone.known(b))
        phone.forget()
        self.assertFalse(phone.known(b))

    def test_pairing_again_replaces_a_dead_pair(self):
        old = phone.pair(phone.code(), "My phone")
        other = phone.pair(phone.code(), "Tablet")
        d = phone.load()
        for p in d["phones"]:
            p["seen"] = "2026-01-01T00:00:00"  # neither has visited for a while
            p["at"] = "2026-01-01T00:00:00"
        with mock.patch.object(phone.time, "time", return_value=phone._when("2026-01-02T00:00:00")):
            phone._save(d)
            new = phone.pair(phone.code(), "my phone")
            self.assertFalse(phone.known(old))  # its browser lost the key, so the old pair is gone
            self.assertTrue(phone.known(new))
            self.assertTrue(phone.known(other))
            self.assertEqual(len(phone.load()["phones"]), 2)

    def test_a_phone_in_use_is_not_replaced(self):
        a = phone.pair(phone.code(), "My phone")
        b = phone.pair(phone.code(), "My phone")  # a second phone with the same name, while the first is in use
        self.assertTrue(phone.known(a))
        self.assertTrue(phone.known(b))

    def test_unvisited_pairs_are_let_go(self):
        key = phone.pair(phone.code(), "Pixel")
        later = time.time() + (phone.FORGET_AFTER + 1) * 86400
        with mock.patch.object(phone.time, "time", return_value=later):
            self.assertFalse(phone.known(key))
            self.assertEqual(phone.load()["phones"], [])

    def test_a_visit_keeps_it(self):
        key = phone.pair(phone.code(), "Pixel")
        soon = time.time() + (phone.FORGET_AFTER - 1) * 86400
        with mock.patch.object(phone.time, "time", return_value=soon):
            self.assertTrue(phone.known(key))  # visits, so the clock starts again
        with mock.patch.object(phone.time, "time", return_value=soon + (phone.FORGET_AFTER - 1) * 86400):
            self.assertTrue(phone.known(key))

    def test_on_is_remembered(self):
        phone.set_on(True)
        self.assertTrue(phone.load()["on"])
        self.assertEqual(phone.load()["port"], phone.PORT)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


class Servers(Home):
    def setUp(self):
        super().setUp()
        self.laptop = ThreadingHTTPServer(("127.0.0.1", 0), web.Handler)
        self.phone = ThreadingHTTPServer(("127.0.0.1", 0), web.PhoneHandler)
        for s in (self.laptop, self.phone):
            threading.Thread(target=s.serve_forever, daemon=True).start()
        self.open = urllib.request.build_opener(NoRedirect)

    def tearDown(self):
        for s in (self.laptop, self.phone):
            s.shutdown()
            s.server_close()
        web.phone_stop()
        super().tearDown()

    def ask(self, server, path, body=None, key=None, header=True):
        headers = {"Content-Type": "application/json"}
        if header:
            headers["X-Objectiva"] = "1"
        if key:
            headers["Cookie"] = f"{phone.COOKIE}={key}"
        req = urllib.request.Request(f"http://127.0.0.1:{server.server_address[1]}{path}", headers=headers,
                                     data=None if body is None else json.dumps(body).encode())
        try:
            r = self.open.open(req)
            return r.status, r.read(), r.headers
        except urllib.error.HTTPError as e:
            return e.code, e.read(), e.headers

    def test_unpaired_phone_only_sees_the_pairing_page(self):
        self.assertEqual(self.ask(self.phone, "/")[0], 303)
        self.assertIn(b"Pair", self.ask(self.phone, "/pair")[1])
        self.assertEqual(self.ask(self.phone, "/defaults")[0], 401)
        self.assertEqual(self.ask(self.phone, "/run", {"lines": ["Ana: I am kind."]})[0], 401)
        self.assertEqual(self.ask(self.phone, "/manifest.webmanifest")[0], 200)
        self.assertEqual(self.ask(self.phone, "/icon-192.png")[1][:4], b"\x89PNG")

    def test_pairing_gives_the_page(self):
        code, out, _ = self.ask(self.phone, "/pair", {"code": "nope"})
        self.assertEqual(code, 400)
        code, out, headers = self.ask(self.phone, "/pair", {"code": phone.code(), "name": "Pixel"})
        self.assertEqual(code, 200)
        cookie = headers["Set-Cookie"]
        self.assertIn("HttpOnly", cookie)
        self.assertIn("SameSite=Strict", cookie)
        key = cookie.split(";")[0].split("=", 1)[1]
        self.assertEqual(self.ask(self.phone, "/", key=key)[0], 200)
        d = json.loads(self.ask(self.phone, "/defaults", key=key)[1])
        self.assertTrue(d["phone"])
        self.assertEqual(d["build"], web.BUILD)
        self.assertEqual(self.ask(self.phone, "/run", {"lines": ["Ana: I am kind."]}, key=key)[0], 200)
        self.assertEqual(self.ask(self.phone, "/pieces/list", {}, key=key)[0], 200)
        # pieces need the page's header too, and updates and phone access stay on the laptop
        self.assertEqual(self.ask(self.phone, "/pieces/list", {}, key=key, header=False)[0], 403)
        self.assertEqual(self.ask(self.phone, "/update/check", {}, key=key)[0], 403)
        self.assertEqual(self.ask(self.phone, "/phone/off", {}, key=key)[0], 403)
        phone.forget()
        self.assertEqual(self.ask(self.phone, "/defaults", key=key)[0], 401)

    def test_laptop_lists_only_connected_phones(self):
        a = phone.pair(phone.code(), "Pixel")
        b = phone.pair(phone.code(), "Tablet")
        status = lambda: json.loads(self.ask(self.laptop, "/phone/status", {})[1])
        self.assertEqual(status()["phones"], [])  # paired, but neither has opened the page yet
        self.assertEqual(status()["idle"], 2)
        self.assertEqual(self.ask(self.phone, "/here", key=a)[0], 204)
        self.assertEqual(self.ask(self.phone, "/here")[0], 401)
        self.assertEqual([p["name"] for p in status()["phones"]], ["Pixel"])
        later = time.time() + phone.LIVE + 1
        with mock.patch.object(phone.time, "time", return_value=later):
            self.assertEqual(status()["phones"], [])  # quiet for five minutes: off the list
            self.assertTrue(phone.known(a))  # but still paired, so it comes back without the code
        self.assertEqual([p["name"] for p in status()["phones"]], ["Pixel"])
        self.assertEqual(self.ask(self.phone, "/bye", {}, key=a)[0], 204)  # page closed: off at once
        self.assertEqual(status()["phones"], [])
        self.ask(self.phone, "/here", key=b)
        d = json.loads(self.ask(self.laptop, "/phone/forget-idle", {})[1])
        self.assertEqual([p["name"] for p in d["phones"]], ["Tablet"])
        self.assertEqual(d["idle"], 0)
        self.assertFalse(phone.known(a))

    def test_laptop_page_turns_it_on_and_off(self):
        d = json.loads(self.ask(self.laptop, "/defaults")[1])
        self.assertFalse(d["phone"])
        self.assertEqual(self.ask(self.laptop, "/phone/status", {}, header=False)[0], 403)
        with mock.patch.object(phone, "PORT", 0), mock.patch.object(phone, "lan_address", return_value="192.168.1.9"):
            d = json.loads(self.ask(self.laptop, "/phone/on", {})[1])
            self.assertTrue(d["on"] and d["running"])
            self.assertTrue(d["url"].startswith("http://192.168.1.9:"))
            self.assertEqual(len(d["code"]), 6)
            self.assertTrue(d["qr"].startswith("<svg"))
            d = json.loads(self.ask(self.laptop, "/phone/off", {})[1])
        self.assertFalse(d["on"] or d["running"])
        self.assertIsNone(d["url"])


if __name__ == "__main__":
    unittest.main()
