#!/usr/bin/env python3
"""Rebuild the latest cumulative PDF from the previous volume and the new single paper.

The previous volume must be present in output/. Requires PyMuPDF.
The output is checked page by page against both inputs, including link destinations.
"""
from pathlib import Path
import hashlib
import json
from tempfile import TemporaryDirectory

import fitz


def merge(previous, paper, index, title, target):
    # Preserve all preceding pages, link annotations and document resources in situ.
    old = fitz.open(previous)
    new = fitz.open(paper)
    offset = len(old)
    added_pages = len(new)
    toc = old.get_toc(False)
    old.insert_pdf(new, links=False)
    toc.append([1, f"第 {index:03d} 篇　{title}", offset + 1])
    for level, label, page, dest in new.get_toc(False):
        dest = dict(dest)
        bound = dest["page"]
        if dest["kind"] == fitz.LINK_NAMED:
            dest["to"] = dest["to"] * new[bound].transformation_matrix
        dest.update(kind=fitz.LINK_GOTO, page=bound + offset)
        toc.append([level + 1, label, page + offset, dest])
    for page in new:
        target_page = old[offset + page.number]
        for link in page.get_links():
            kind = link["kind"]
            if kind == fitz.LINK_URI:
                target_page.insert_link(dict(kind=kind, uri=link["uri"], **{"from": link["from"]}))
            else:
                dest = link["page"]
                if kind not in (fitz.LINK_NAMED, fitz.LINK_GOTO) or not 0 <= dest < len(new):
                    raise ValueError(f"Unsupported link target on page {page.number + 1}")
                point = link["to"]
                if kind == fitz.LINK_NAMED:
                    point = point * new[dest].transformation_matrix
                target_page.insert_link(dict(kind=fitz.LINK_GOTO, page=dest + offset, to=point,
                                        **{"from": link["from"]}))
    old.set_toc(toc)
    old.set_metadata({**old.metadata, "title":f"OpenAI math 中文全译：第 001 至 {index:03d} 篇"})
    # Each prior volume has already been compressed. Discard obsolete objects
    # without comparing every object in the growing volume for duplicates.
    old.save(target, garbage=1, deflate=True, use_objstms=1, compression_effort=100)
    old.close()
    new.close()
    return verify_cumulative(previous, paper, index, title, target)


def verify_cumulative(previous, paper, index, title, target):
    with fitz.open(previous) as source, fitz.open(paper) as single, fitz.open(target) as out:
        offset = len(source)
        added_pages = len(single)
        expected = source.get_toc() + [[1, f"第 {index:03d} 篇　{title}", offset + 1]]
        expected.extend([level + 1, heading, page + offset] for level, heading, page in single.get_toc())
        if len(out) != offset + added_pages or out.get_toc() != expected:
            raise ValueError("Invalid cumulative page count or table of contents")
    for source_path, start, count in ((previous, 0, offset), (paper, offset, added_pages)):
        # MuPDF caches fonts and page objects as the volume grows. Reopen each
        # batch to free those caches while checking every page and destination.
        for first in range(0, count, 80):
            with fitz.open(source_path) as doc, fitz.open(target) as out:
                for i in range(first, min(first + 80, count)):
                    verify_page(doc, i, out, start)
            fitz.TOOLS.store_shrink(100)
    return offset + added_pages


def verify_page(doc, i, out, start):
    page = doc[i]
    merged = out[start + i]
    if page.get_text() != merged.get_text() or page.rect != merged.rect:
        raise ValueError(f"Page text or size changed on cumulative page {start + i + 1}")
    original_links = page.get_links()
    output_links = merged.get_links()
    if len(original_links) != len(output_links):
        raise ValueError(f"Link count changed on cumulative page {start + i + 1}")
    for before, after in zip(original_links, output_links):
        if before["from"] != after["from"]:
            raise ValueError("Link rectangle changed")
        if before["kind"] == fitz.LINK_URI:
            if before["uri"] != after["uri"]:
                raise ValueError("External link target changed")
        else:
            point = before["to"]
            if before["kind"] == fitz.LINK_NAMED:
                point = point * doc[before["page"]].transformation_matrix
            if (after["kind"] != fitz.LINK_GOTO or after["page"] != before["page"] + start
                    or abs(point - after["to"]) >= 0.1):
                raise ValueError("Internal link destination changed")


def main():
    root = Path(__file__).resolve().parents[1]
    state = json.loads((root / 'handoff_state.json').read_text(encoding='utf-8'))
    publication = json.loads((root / 'math_translation/publication_manifest.json').read_text(encoding='utf-8'))
    last = state['records'][-1]
    prior = publication['previous_combined'][-1]
    previous = root / 'output' / prior['filename']
    single = root / last['pdf']
    for path, digest in [(previous, prior['sha256']), (single, last['pdf_sha256'])]:
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected input digest for {path.name}")
    out = root / 'runtime' / 'combined' / Path(state['combined']['pdf']).name
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as scratch:
        tmp = Path(scratch) / out.name
        pages = merge(previous, single, last['index'], last['title_zh'], tmp)
        if pages != state['combined']['pages']:
            raise ValueError("Page count differs from the current handoff record")
        tmp.replace(out)
    print(json.dumps({'pdf':str(out), 'pages':pages, 'same_page_text_rectangles_and_link_targets':True}, ensure_ascii=False))


if __name__ == '__main__':
    main()
