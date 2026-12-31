"""Read-only upstream monitor. Python 3.11+. Run from the translation repository root.

Fetch CONTENTS.md and Git tree metadata only. A new title or matching name
never suffices to merge different source versions. Review the report before
updating the pinned catalogue. API/format/integrity failures are fatal.
"""
import base64
import csv
import hashlib
import html
import json
import os
from pathlib import Path
import re
import sys
import time
import unicodedata
from urllib.error import HTTPError, URLError
from urllib.parse import unquote
from urllib.request import Request, urlopen

API = "https://api.github.com/repos/openai/math/git/"
PREFIX = "https://github.com/openai/math/blob/"
ROOT = Path("paper_updates")
REPORT = Path("runtime/upstream.json")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def oid(value):
    check(re.fullmatch(r"[0-9a-f]{40}", value), "Invalid Git object id")
    return value


def api(resource):
    headers = {"User-Agent": "openai-math-chinese-translation-monitor"}
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    request = Request(API + resource, headers=headers)
    for attempt in range(3):
        try:
            with urlopen(request, timeout=60) as response:
                return json.load(response)
        except (URLError, TimeoutError) as exc:
            if attempt == 2 or (isinstance(exc, HTTPError)
                                and exc.code < 500 and exc.code != 429):
                raise
            time.sleep(2 ** (attempt + 1))


def tree(sha, recursive=False):
    raw = api("trees/" + oid(sha) + ("?recursive=1" if recursive else ""))
    check(raw.get("truncated") is False, "Git tree truncated or incomplete")
    rows = {x["path"]: (x["type"], oid(x["sha"])) for x in raw["tree"]}
    check(len(rows) == len(raw["tree"]), "Duplicate Git path")
    return rows


def parse_contents(text):
    count = re.search(r"(?m)^\*\*([\d,]+) manuscripts covering ", text)
    check(count, "CONTENTS.md has no recognized manuscript count")
    entries = {}
    for line in text.splitlines():
        if not line.startswith("&emsp;["):
            continue
        match = re.fullmatch(r"&emsp;\[(.+)\]\((preprints/.+?\.pdf)\)(.*)", line)
        check(match, "Unrecognized manuscript record in CONTENTS.md")
        title, link, note = match.groups()
        path = unquote(link)
        check(path not in entries, "Duplicate manuscript path")
        entries[path] = {"title": title, "note": note.strip()}
    check(len(entries) == int(count[1].replace(",", "")) > 0,
          "Parsed count disagrees with CONTENTS.md")
    return entries


def snapshot(commit, observed=None):
    # Do not recursively walk the repository root: lean/ exceeds GitHub limits.
    root = tree(api("commits/" + oid(commit))["tree"]["sha"])
    if observed is not None:
        # A single tree id detects any Lean source or dependency change, even
        # when the full tree would be truncated by the recursive GitHub API.
        observed.update({name: root.get(name, (None, None))[1] for name in
                         ("lean", "overview.tex", "overview.pdf", "history.md")})
    kind, digest = root["CONTENTS.md"]
    check(kind == "blob" and root["preprints"][0] == "tree", "Unexpected layout")
    blob = api("blobs/" + digest)
    check(blob["encoding"] == "base64", "Unexpected CONTENTS.md encoding")
    data = base64.b64decode(blob["content"])
    check(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == digest,
          "CONTENTS.md object mismatch")
    entries = parse_contents(data.decode("utf-8-sig"))
    files = {"preprints/" + path: sha
             for path, (kind, sha) in tree(root["preprints"][1], True).items()
             if kind == "blob"}
    check(entries.keys() <= files.keys(), "Missing linked manuscript blob")
    return entries, files


def catalogue():
    state = json.loads((ROOT / "progress.json").read_text(encoding="utf-8"))
    baseline = oid(state["current_commit"])
    with (ROOT / state["catalogue"]).open(newline="", encoding="utf-8-sig") as f:
        rows = list(csv.reader(f))[1:]
    check([r[0] for r in rows] ==
          [str(i + 1) for i in range(state["current_total"])] + ["VP"],
          "Catalogue sequence or scope mismatch")
    prefix = PREFIX + baseline + "/"
    check(all(r[5].startswith(prefix) for r in rows), "Unpinned catalogue URL")
    index = {unquote(r[5][len(prefix):]): {"id": r[0], "title": r[2]}
             for r in rows}
    check(len(index) == len(rows), "Duplicate catalogue path")
    return baseline, index


def title_key(title):
    plain = html.unescape(re.sub(r"<[^>]+>", " ", title))
    return " ".join(unicodedata.normalize("NFC", plain).casefold().split())


def compare(index, previous, current):
    old, before = previous
    new, after = current
    check(set(old) == {p for p, x in index.items() if x["id"] != "VP"},
          "Pinned catalogue disagrees with upstream baseline")
    check(index.keys() <= before.keys(), "Missing pinned PDF (including VP)")
    known = {p: old.get(p, {"title": x["title"], "note": ""}) for p, x in index.items()}
    changes = []
    inventory = []
    # Include unlisted historical inputs and other titles from the same
    # update. The result must not depend on which new path sorts first.
    def group(entries, key):
        result = {}
        for path, value in entries.items():
            result.setdefault(key(value), set()).add(path)
        return result

    old_blobs = group({p: before[p] for p in known}, str)
    new_blobs = group({p: after[p] for p in new}, str)
    old_titles = group(known, lambda x: title_key(x["title"]))
    new_titles = group(new, lambda x: title_key(x["title"]))
    # Compare detailed non-PDF source objects, including supplementary files.
    other = []
    changed_companions = set()
    # A collection may have one subdirectory per article. Attribute an
    # auxiliary file to the nearest directory that contains a listed PDF.
    # Keep series-wide material in other_changed_blobs without claiming
    # that every paper has changed.
    folders = {p.rsplit("/", 1)[0] for p in set(known) | set(new)}
    for path in sorted(set(before) | set(after)):
        if before.get(path) == after.get(path):
            continue
        if path not in known and path not in new:
            parent = path.rsplit("/", 1)[0]
            while "/" in parent and parent not in folders:
                parent = parent.rsplit("/", 1)[0]
            if parent in folders:
                changed_companions.add(parent)
            other.append({"path": path, "before": before.get(path), "after": after.get(path)})
    for path in sorted(set(known) | set(new)):
        prior = known.get(path)
        active = new.get(path)
        pdf = after.get(path)
        record = {"path": path, "id": index.get(path, {}).get("id"),
                  "baseline": prior, "current": active,
                  "old_blob": before.get(path), "blob": pdf}
        flags = []
        if prior and path in old and not active:
            flags.append("unlisted" if pdf else "removed")
        if prior and path not in old and active:
            flags.append("legacy_relisted")
        if prior and not pdf and path not in old:
            flags.append("legacy_removed")
        if prior and active and prior != active:
            flags.append("title_or_note_changed")
        if prior and pdf and pdf != before[path]:
            flags.append("revised_pdf")
        if not prior:
            same = old_blobs.get(pdf, set())
            concurrent = new_blobs[pdf] - {path}
            key = title_key(active["title"])
            related = sorted((old_titles.get(key, set()) | new_titles[key]) - {path})
            if same:
                flags.append("same_blob_new_path")
            elif concurrent:
                flags.append("same_blob_in_snapshot")
            elif related:
                flags.append("same_title_new_version")
            else:
                flags.append("new")
            record.update(same_blob=sorted(same | concurrent), same_title=related)
        if path.rsplit("/", 1)[0] in changed_companions and prior:
            flags.append("source_or_companion_changed")
        record["changes"] = flags
        inventory.append(record)
        if flags:
            changes.append({"path": path, "changes": flags})
    return {"listed": len(new), "inventory": inventory, "review": changes,
            "other_changed_blobs": other}


def main():
    REPORT.parent.mkdir(exist_ok=True)
    try:
        baseline, index = catalogue()
        head = oid(api("ref/heads/main")["object"]["sha"])
        before, after = {}, {}
        old = snapshot(baseline, before)
        if baseline == head:
            after.update(before)
            current = old
        else:
            current = snapshot(head, after)
        report = compare(index, old, current)
        roots = {name: {"before": obj, "after": after[name]}
                 for name, obj in before.items() if obj != after[name]}
        report.update(root_changes=roots, root_objects=after)
        report.update(status="ok", baseline=baseline, upstream=head)
        summary = (f"openai/math @ {head} | 在列 {report['listed']} 篇，"
                   f"稿件变动 {len(report['review'])} 项，"
                   f"其他预印本文件变动 {len(report['other_changed_blobs'])} 项，"
                   f"另行跟踪的根目录对象变动 {', '.join(roots) or '无'}。"
                   "详见 runtime/upstream.json，需复核后再调整目录。")
    except Exception as exc:
        report = {"status": "error", "error_type": type(exc).__name__}
        summary = f"上游检查失败（{type(exc).__name__}），不得推断无变动。"
        print(str(exc), file=sys.stderr)
    REPORT.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                      encoding="utf-8")
    print(summary)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as f:
            f.write(summary + "\n\n")
    return 0 if report["status"] == "ok" else 1


if __name__ == "__main__":
    sys.exit(main())
