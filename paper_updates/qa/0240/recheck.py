"""Rational table recomputation and manual-number links in paper 240."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re

BASE = Path(__file__).resolve().parents[2]
ORIGINAL = BASE / "original/0240/build/part-1.tex"
CHINESE = BASE / "translated/0240/part-1.tex"
PI_LO, PI_HI = Q("3.14159"), Q("3.14160")
ERROR = Q(".6")**15 / 15


def atan(x):
    assert abs(x) <= Q(".6")
    return sum((-1)**i * x**(2*i + 1) / (2*i + 1) for i in range(7))


def arrays(src):
    blocks = re.findall(r"\\begin\{array\}\{c\|ccc\}(.*?)\\end\{array\}", src, re.S)
    assert len(blocks) == 2
    for data in blocks:
        rows = data.split(r"\hline")[1].strip().split(r"\\")
        assert len(rows) == 5
        yield [tuple(Q(item.strip()) for item in line.split("&")) for line in rows]


def table():
    a = ORIGINAL.read_text(encoding="utf-8")
    b = CHINESE.read_text(encoding="utf-8")
    values, bounds = arrays(a)
    assert (values, bounds) == tuple(arrays(b))
    for source in (a, b):
        t = re.sub(r"\s+", "", source)
        for item in [r"M<\tfrac12-\tfrac2\pi\arctan(\exp(-\pi/S))-.0002",
                     r"J_*<\tfrac1\pi(\arctan(S+w)+\arctan(S-w))-.0002",
                     r"T_{\rmlim}(v):=6f(v)-.1",
                     r"\max\left\{2.006/M,\,1.005/(J_*-(1+2J_*/M)^2M/16)\right\}"]:
            assert item in t, item
    for i, ((w, s, m, j), (row, first, second, last)) in enumerate(zip(values, bounds), 1):
        assert i == w == row
        x = 1 / sum((PI_LO / s)**k / factorial(k) for k in range(13))
        lo_m = Q(1, 2) - 2 * (atan(x) + ERROR) / PI_LO - Q(".0002")
        numerator = PI_LO / 2 - atan(1 / (s + w)) + atan(s - w) - 2 * ERROR
        assert numerator > 0
        lo_j = numerator / PI_HI - Q(".0002")
        denominator = j - (1 + 2*j/m)**2 * m / 16
        assert denominator > 0
        maximum = max(Q("2.006") / m, Q("1.005") / denominator)
        u = (w - 1)**2 / 20
        lo_t = 6 * (1 + u + u*u/2) - Q(".1")
        print(i, *(round(float(v), 8) for v in (lo_m, lo_j, maximum, lo_t)))
        assert lo_m >= first > m and lo_j >= second > j
        assert lo_t > last >= maximum


def links():
    import fitz
    data = CHINESE.read_text(encoding="utf-8")
    ids = [str(i) for i in range(1, 10)]
    assert re.findall(r"\\tag\{(\d)\}", data) == ids
    assert re.findall(r"\\hypertarget\{eq-(\d)\}", data) == ids
    expected = re.findall(r"\\hyperlink\{eq-(\d)\}\{（(\d)）\}", data)
    assert len(expected) == 23 and all(a == b for a, b in expected)
    with fitz.open(BASE / "output/240_zh.pdf") as pdf:
        anchors = pdf.resolve_names()
        actual = []
        for i in ids:
            anchor = anchors["eq-" + i]
            pg = pdf[anchor["page"]]
            glyphs = [w for w in pg.get_text("words") if w[0] > 490 and w[4] == f"({i})"]
            assert len(glyphs) == 1 and 0 <= glyphs[0][1] - (pg.rect.height - anchor["to"][1]) < 70
        for pg in pdf:
            for link in pg.get_links():
                name = link.get("nameddest", "")
                if name.startswith("eq-"):
                    assert link["page"] == anchors[name]["page"]
                    actual.append(name[3:])
        assert actual == [a for a, _ in expected]
        print("equation tags and in-text links", len(ids), len(actual))


if __name__ == "__main__":
    table()
    links()
