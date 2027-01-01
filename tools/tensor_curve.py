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


def check_citations(a, b, locations):
    # A label may occur with different section references in the same paper.
    pat = re.compile(r"\\cite(?:\[([^]]*)\])?\{([^}]*)\}")
    original = pat.findall(a)
    require(set(loc for loc, key in original if loc) == set(locations), "locator inventory")
    expected = [(locations.get(loc, loc), key) for loc, key in original]
    require(pat.findall(b) == expected, "citation, locator or order changed")
    links = r"\\(?:href|url|nolinkurl)\{([^}]+)\}"
    require(re.findall(links, a) == re.findall(links, b), "link destination changed")


def check_references(a, b, expected):
    key = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    original, edited = [re.split(key, t.split(r"\begin{thebibliography}")[-1])[1:]
                        for t in (a, b)]
    require(len(original) == len(edited) == 2 * len(expected) and
            original[::2] == edited[::2], "bibliography key or order")
    for label, src, zh, title in zip(original[::2], original[1::2], edited[1::2], expected):
        require(re.search(r"[\u4e00-\u9fff]", title), "missing Chinese title: " + label)
        annotation = "\\par\n\\nopagebreak[4]\n译名《" + title + "》。"
        require(zh.count(annotation) == 1, "bibliography title: " + label)
        require(zh.replace(annotation, "").strip() == src.strip(), "entry modified: " + label)
    return b.replace("\\par\n\\nopagebreak[4]\n译名《", "\n译名《")


def prepare(pa, a, pb, b, index, sha256):
    path = Path(__file__).resolve().parents[1] / 'paper_updates/qa' / f'{index:04d}'
    data = json.loads((path/'parallel.json').read_bytes())
    require((data['index'], data['sha256']) == (index, sha256), "source pin")
    source_title, print_title = data['printedtitle']
    require(pa.count(source_title) == pb.count(print_title) == 1, "printed title")
    pb = pb.replace(print_title, source_title)
    check_citations(a, b, data['locators'])
    b = check_references(a, b, data['titles'])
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
