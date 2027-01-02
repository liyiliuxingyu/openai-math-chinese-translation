"""Validate editorial changes to the December 30 arithmetic tensor curve papers.

This supplements structure.py. Only paired, reviewed phrases are restored
in memory, before comparing the entire mathematical content in both trees.
"""
from pathlib import Path
import json
import re


def require(ok, why):
    if not ok:
        raise ValueError("Arithmetic tensor curve: " + why)


def block_ranges(source):
    """Partition the entire file into inclusive, 1-based source ranges."""
    text = source.splitlines()
    starts = []

    def start(key, line):
        require(not starts or line > starts[-1][1], f"unexpected {key} at {line}")
        starts.append((key, line))

    def first(marker, pos=1):
        return next(i for i, s in enumerate(text[pos-1:], pos) if s.startswith(marker))

    start("preamble", 1)
    start("title", first(r"\title{"))
    start("abstract", first(r"\begin{abstract}"))
    begin = first(r"\section{", first(r"\end{abstract}"))
    refs = first(r"\begin{thebibliography}")
    end = max(i for i, s in enumerate(text[:refs-1], 1) if s.startswith(r"\bookmarksetup{startatroot}"))
    figure = False
    new = True
    k = 0
    for line in range(begin, end):
        s = text[line-1]
        if not s.strip():
            new = not figure
            continue
        if new:
            k += 1
            start(f"body-{k:03d}", line)
        new = False
        if r"\begin{tikzpicture}" in s:
            require(not figure, "nested picture")
            figure = True
        if r"\end{tikzpicture}" in s:
            require(figure, "unmatched picture")
            figure = False
    require(not figure, "open picture")
    start("references", end)
    for line in range(refs+1, len(text)+1):
        m = re.match(r"\\bibitem(?:\[[^]]+\])?\{([^}]+)\}", text[line-1])
        if m:
            start("bib-" + m[1], line)
    start("end", first(r"\end{thebibliography}", refs))
    ranges = []
    for (key, a), (_, b) in zip(starts, starts[1:]+[("", len(text)+1)]):
        block = "\n".join(text[a-1:b-1]).strip()
        require(block, "empty " + key)
        # Ranges include trailing blank lines, so no lines fall outside them.
        markers = re.findall(r"\\(?:begin|end|label|(?:sub)*section|part|cite|ref|eqref|"
                             r"\[|\]|\(|\))", block)
        ranges.append((key, a, b-1, markers))
    return ranges


def coverage(en, zh):
    a, b = block_ranges(en), block_ranges(zh)
    require(len(a) == len(b), "block partition")
    result = ["block\ten_start\ten_end\tzh_start\tzh_end"]
    for (key, i, j, markers), (name, x, y, other) in zip(a, b):
        require(key == name, "bibliographic order / block mismatch " + key)
        if key.startswith("body-") or key == "abstract":
            require(markers == other, f"{key} marker order, en:{i} zh:{x}")
        result.append(f"{key}\t{i}\t{j}\t{x}\t{y}")
    return "\n".join(result) + "\n"


def check_citations(a, b, locations):
    # A label may occur with different section references in the same paper.
    pat = re.compile(r"\\cite(?:\[([^]]*)\])?\{([^}]*)\}")
    original = pat.findall(a)
    require(set(loc for loc, key in original if loc) == set(locations), "locator inventory")
    expected = [(locations.get(loc, loc), key) for loc, key in original]
    require(pat.findall(b) == expected, "citation, locator or order changed")
    links = r"\\(?:href|url|nolinkurl)\{([^}]+)\}"
    require(re.findall(links, a) == re.findall(links, b), "link destination changed")


def check_references(a, b, expected, notes):
    key = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    original, edited = [re.split(key, t.split(r"\begin{thebibliography}")[-1])[1:]
                        for t in (a, b)]
    require(len(original) == len(edited) == 2 * len(expected) and
            original[::2] == edited[::2], "bibliography key or order")
    require(set(notes) <= {str(i) for i in range(1, len(expected)+1)}, "annotation index")
    pairs = zip(original[::2], original[1::2], edited[1::2], expected, strict=True)
    for i, (label, src, zh, title) in enumerate(pairs, start=1):
        require(re.search(r"[\u4e00-\u9fff]", title), "missing Chinese title: " + label)
        annotation = "\\par\n\\nopagebreak[4]\n译名《" + title + "》。"
        note = notes.get(str(i), '')
        require(zh.count(annotation + note) == 1, "bibliography title: " + label)
        require(zh.replace(annotation + note, "").strip() == src.strip(), "entry modified: " + label)
        if note:
            require(b.count(annotation + note) == 1, "bibliographic note: " + label)
            b = b.replace(annotation + note, annotation)
    return b.replace("\\par\n\\nopagebreak[4]\n译名《", "\n译名《")


def prepare(pa, a, pb, b, index, sha256):
    path = Path(__file__).resolve().parents[1] / 'paper_updates/qa' / f'{index:04d}'
    data = json.loads((path/'parallel.json').read_bytes())
    require((data['index'], data['sha256']) == (index, sha256), "source pin")
    source_title, print_title = data['printedtitle']
    require(pa.count(source_title) == pb.count(print_title) == 1, "printed title")
    pb = pb.replace(print_title, source_title)
    check_citations(a, b, data['locators'])
    # The general locator tokenizer sees the initial S of TeX's S\"atze
    # as a reference letter. The keyed comparison above already checked
    # the whole locator, including the range and the translation.
    if index in (796, 798):
        de = r'\cite[S\"atze~3--4]{hFaltings83}'
        zh = r'\cite[定理~3--4]{hFaltings83}'
        require(a.count(de) == b.count(zh) == 1, "Faltings locator")
        b = b.replace(zh, de)
    b = check_references(a, b, data['titles'], data.get('bibliographic_notes', {}))
    # Each annotation is embedded in a diagram, a math environment or an
    # inline formula. Check count and placement by restoring the literal.
    for source, rendered in data['literals']:
        require(source != rendered and a.count(source) == b.count(rendered) > 0,
                "math or diagram text: " + source)
        b = b.replace(rendered, source)
    math = re.compile(r"\\begin\{(tikzpicture|equation\*?|align\*?|gather\*?|multline\*?|alignat\*?)\}"
                      r".*?\\end\{\1\}|\\\[.*?\\\]|\\\(.*?\\\)|(?<!\\)\$(?:\\\$|[^$])+?\$", re.S)

    def expressions(t):
        return [m[0] for m in math.finditer(t.split(r"\begin{thebibliography}")[0])]

    require(expressions(a) == expressions(b), "literal formula or vector figure mismatch")
    return pa, a, pb, b
