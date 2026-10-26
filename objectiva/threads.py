"""Public discussion threads from a link: who said what, and to whom.

    reddit.com/r/<sub>/comments/<id>/...     read through Reddit's public .json view
    news.ycombinator.com/item?id=<id>        read through the Hacker News search API (hn.algolia.com)

A thread becomes turns in time order: the post first, then every comment, each addressed to
the author of what it replies to. That is what ingest.to_lines needs to turn "you are not
kind" into "Bea>Ana: You are not kind.". Deleted comments, bots and quoted text (lines that
start with ">", which are someone else's words) are left out. Reddit hides very long threads
behind "load more"; those comments are counted as not loaded.

Other forums have no common format, so they go through the paste box (ingest.parse_transcript).
"""

from __future__ import annotations

import html
import json
import re
from urllib.parse import parse_qs, urlparse

from . import net

SKIP_AUTHORS = {"[deleted]", "[removed]", "AutoModerator", None, ""}
LIMIT = 2000  # comments read from one thread


def _clean(text: str) -> str:
    """Comment text without quotes of others, links or markup."""
    text = re.sub(r"(?i)<p>|<br\s*/?>", "\n", text)
    text = html.unescape(re.sub(r"<[^>]+>", "", text))
    keep = [ln for ln in text.splitlines() if not ln.lstrip().startswith(">")]
    text = "\n".join(keep)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)  # [words](link) -> words
    text = re.sub(r"https?://\S+", "", text)
    return re.sub(r"[*_~`#]+", "", text).strip()


def _turns(items: list[dict]) -> tuple[list[dict], int]:
    """Items {"id", "parent", "author", "text", "time"} in time order, each "to" its parent's author."""
    by_id = {it["id"]: it for it in items}
    turns, skipped = [], 0
    for it in sorted(items, key=lambda x: (x["time"] or 0)):
        if it["author"] in SKIP_AUTHORS or not it["text"].strip():
            skipped += 1
            continue
        turn = {"speaker": it["author"], "text": it["text"]}
        parent = by_id.get(it["parent"])
        if parent and parent["author"] not in SKIP_AUTHORS and parent["author"] != it["author"]:
            turn["to"] = parent["author"]
        turns.append(turn)
    return turns, skipped


def reddit(data: list, source: str) -> dict:
    """A thread from Reddit's .json view: [the post's listing, the comments' listing]."""
    post = data[0]["data"]["children"][0]["data"]
    items = [{"id": "t3_" + post["id"], "parent": None, "author": post.get("author"), "time": post.get("created_utc"),
              "text": _clean(post.get("title", "") + ".\n" + (post.get("selftext") or ""))}]
    hidden = 0

    def walk(children):
        nonlocal hidden
        for ch in children:
            if ch.get("kind") == "more":
                hidden += ch["data"].get("count", 0)
                continue
            if ch.get("kind") != "t1" or len(items) > LIMIT:
                continue
            d = ch["data"]
            items.append({"id": "t1_" + d["id"], "parent": d.get("parent_id"), "author": d.get("author"),
                          "time": d.get("created_utc"), "text": _clean(d.get("body") or "")})
            if isinstance(d.get("replies"), dict):
                walk(d["replies"]["data"]["children"])

    walk(data[1]["data"]["children"])
    turns, skipped = _turns(items)
    return {"title": post.get("title", ""), "source": source, "turns": turns, "skipped": skipped, "not_loaded": hidden}


def hacker_news(item: dict, source: str) -> dict:
    """A thread from the Hacker News search API's item view (comments nested under "children")."""
    items = []

    def walk(it, parent):
        if len(items) > LIMIT:
            return
        text = it.get("text") or ""
        if parent is None:
            text = (it.get("title") or "") + ".\n" + text
        items.append({"id": it["id"], "parent": parent, "author": it.get("author"), "time": it.get("created_at_i"),
                      "text": _clean(text)})
        for ch in it.get("children") or []:
            walk(ch, it["id"])

    walk(item, None)
    turns, skipped = _turns(items)
    return {"title": item.get("title") or "", "source": source, "turns": turns, "skipped": skipped, "not_loaded": 0}


def _reddit_json(u, get) -> list:
    """The thread behind any form of Reddit link, through the first address Reddit answers.

    Links come as /r/<sub>/comments/<id>/<title>/, with a comment on the end (/comment/<cid>/),
    as app share links (/r/<sub>/s/<code>, which redirect to the thread) or as redd.it/<id>.
    The thread's id is all Reddit's .json view needs, so that is what is asked for, on www and
    then on old.reddit."""
    m = re.search(r"/comments/([a-z0-9]+)", u.path, re.I)
    post = m.group(1) if m else u.path.strip("/") if u.hostname == "redd.it" else None
    if post is None and "/s/" in u.path:  # a share link: the thread's address is in the page it leads to
        page = get(u.geturl(), {"Accept": "text/html"}).decode("utf-8", "replace")
        found = re.search(r"/comments/([a-z0-9]+)", page)
        post = found.group(1) if found else None
    if not post or not re.fullmatch(r"[a-z0-9]+", post, re.I):
        raise ValueError("that Reddit link is not a thread; open the post and copy its link")
    tried = []
    for site in ("www.reddit.com", "old.reddit.com", "api.reddit.com"):
        try:
            return json.loads(get(f"https://{site}/comments/{post}.json?limit=500&raw_json=1", {"Accept": "application/json"}))
        except net.Refused as e:
            tried.append(f"{site} {e.code}")
            if e.code not in (403, 404, 429):
                raise
    raise ValueError(f"Reddit would not give the thread to this app ({', '.join(tried)}). Your browser can still get it: "
                     f"open https://www.reddit.com/comments/{post}.json in your browser, save the page with Ctrl+S, then "
                     "press \"Open a saved thread\" here and pick the saved file")


def read_saved(text: str, source: str = "a saved file") -> dict:
    """A thread saved from the browser: Reddit's .json view or a Hacker News API item."""
    try:
        data = json.loads(text)
        if isinstance(data, list) and data and data[0].get("kind") == "Listing":
            return reddit(data, source)
        if isinstance(data, dict) and "children" in data and "author" in data:
            return hacker_news(data, source)
    except (KeyError, IndexError, TypeError, AttributeError, json.JSONDecodeError) as e:
        raise ValueError("that file is not a saved Reddit or Hacker News thread") from e
    raise ValueError("that file is not a saved Reddit or Hacker News thread")


def read_link(url: str, get=None) -> dict:
    """The thread at a Reddit or Hacker News link. `get` fetches a URL (net.get unless given)."""
    get = get or net.get
    u = urlparse(url.strip() if "://" in url else "https://" + url.strip())
    host = (u.hostname or "").lower()
    try:
        if host.endswith("reddit.com") or host == "redd.it":
            return reddit(_reddit_json(u, get), url)
        if host == "news.ycombinator.com":
            ids = parse_qs(u.query).get("id")
            if not ids or not ids[0].isdigit():
                raise ValueError("that Hacker News link has no item id; open the discussion and copy its link")
            return hacker_news(json.loads(get(f"https://hn.algolia.com/api/v1/items/{ids[0]}", {"Accept": "application/json"})), url)
    except net.Refused as e:
        raise ValueError(f"the site would not give the thread (it answered {e.code}); it may be private, deleted or busy") from e
    except ConnectionError as e:
        raise ValueError(f"could not reach the site. {e}") from e
    except (KeyError, IndexError, TypeError, json.JSONDecodeError) as e:
        raise ValueError("the site answered, but not with a thread this can read") from e
    raise ValueError("links work for Reddit and Hacker News threads; for other sites, paste the conversation as text")
