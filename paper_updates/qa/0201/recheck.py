"""复核第 201 篇附录右尾表的三个有理上界。公式手工转录。
原程序核对最终的较宽界。这里补核表内更细的界，逐项读取两版。
"""

from fractions import Fraction as Q
from pathlib import Path
import re


def check():
    base = Path(__file__).resolve().parents[2]
    low, high = Q("3.221"), Q("3.222")
    g, c = Q("11.5") + 3 * high, 435 + 90 * high
    a_b, a_j, a_r = 3 * high - Q("8.5"), 12 * high - 37, 197 - 60 * high
    bounds = (
        Q(".015") / (2 - 2 * a_b / 3) + (5 * g + 3) / 10**4,
        Q(".06") / (2 - a_j / 6) + (30 * g + 33) / 10**4,
        max((197 - 60 * low) / 100, Q(".3") / (2 + a_r / 30))
        + (210 * g + 321) / 10**4 + 8 * c / 10**6,
    )
    expected = tuple(map(Q, (".024", ".102", ".624")))
    for directory in ("original/0201/build/manuscript", "translated/0201"):
        source = (base / directory / "certificate.tex").read_text(encoding="utf-8")
        table = source.split(r"\begin{array}{c|l|c}")[1].split(r"\end{array}")[0]
        limits = tuple(map(Q, re.findall(r"&\s*(\.\d+)", table)))
        if limits != expected:
            raise ValueError((directory, limits))
        for name, bound, limit in zip("BJR", bounds, limits):
            if not 0 < bound < limit:
                raise ValueError((directory, name, bound, limit))
            print(directory, name, bound, "<", limit)


if __name__ == "__main__":
    check()
