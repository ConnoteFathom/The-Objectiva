"""Step 2 of the outside-ruler test, part 1: collect r/stopdrinking posts with their sobriety badges.

r/stopdrinking shows each member's sober days as a badge next to their name ("123 days"). When the
count goes back down, the person has reset it: a relapse, reported by the badge, not by the words.
That is the outside ruler. The posts come from the Arctic Shift Reddit archive on Hugging Face
(open-index/arctic, monthly Parquet files with author, time, title, body and author_flair_text).

Each monthly shard is downloaded, filtered to the subreddit, and deleted, so disk use stays small.
Progress is kept in OUT.done so a stopped run carries on where it left off.

    python experiments/relapse_data.py --months 2019-01:2020-12 --out stopdrinking.jsonl
"""

import argparse
import json
import os
import time

REPO = "open-index/arctic"
SUB = "stopdrinking"
COLS = ["id", "author", "subreddit", "created_utc", "title", "selftext", "author_flair_text"]


def months(spec: str) -> list[str]:
    a, _, b = spec.partition(":")
    b = b or a
    y, m = map(int, a.split("-"))
    y2, m2 = map(int, b.split("-"))
    out = []
    while (y, m) <= (y2, m2):
        out.append(f"{y:04d}/{m:02d}")
        m += 1
        if m == 13:
            y, m = y + 1, 1
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--months", default="2019-01:2020-12")
    ap.add_argument("--out", default="stopdrinking.jsonl")
    ap.add_argument("--sub", default=SUB)
    args = ap.parse_args()

    import pyarrow.compute as pc
    import pyarrow.parquet as pq
    from huggingface_hub import HfApi, hf_hub_download

    want = months(args.months)
    files = [f for f in HfApi().list_repo_files(REPO, repo_type="dataset")
             if f.startswith("data/submissions/") and f.endswith(".parquet")
             and f[len("data/submissions/"):len("data/submissions/") + 7] in want]
    files.sort()
    done_path = args.out + ".done"
    done = set(open(done_path).read().split()) if os.path.exists(done_path) else set()
    todo = [f for f in files if f not in done]
    print(f"{len(files)} monthly files for {args.months}, {len(todo)} left to read", flush=True)
    if not files:
        raise SystemExit("no files found: the archive layout may have changed")
    t0 = time.time()
    kept = 0
    for i, f in enumerate(todo):
        path = hf_hub_download(REPO, f, repo_type="dataset")
        table = pq.read_table(path, columns=[c for c in COLS if c in pq.read_schema(path).names])
        table = table.filter(pc.equal(pc.utf8_lower(table["subreddit"]), args.sub.lower()))
        with open(args.out, "a", encoding="utf-8") as out:
            for row in table.to_pylist():
                row.pop("subreddit", None)
                out.write(json.dumps(row, ensure_ascii=False, default=str) + "\n")
        kept += table.num_rows
        os.remove(os.path.realpath(path))  # free the disk; only the filtered rows are kept
        with open(done_path, "a") as d:
            d.write(f + "\n")
        print(f"file {i + 1}/{len(todo)} {f[len('data/submissions/'):]}: {table.num_rows} posts "
              f"({kept} so far, {time.time() - t0:.0f}s)", flush=True)
    print(f"done: {kept} new posts in {args.out}", flush=True)


if __name__ == "__main__":
    main()
