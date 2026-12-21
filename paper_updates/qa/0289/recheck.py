"""第 289 篇的有限复算。未覆盖无穷尾部估计或整篇数学证明。"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "original/0289"
TARGET = ROOT / "translated/0289"
SHA = "67eef9421933cb5eb32f717864d8badf0ad5836edf687fee36295cff18793dea"


def pattern_cost():
    # 图 1 展开符号。0,A,B,C 分别编码为 0,±1,±2,±3。
    # 字典记录到达每个状态所用的非零位集合及其重数。
    edges = {0: [(0, 0), (1, 1), (-1, -1)]}
    for s in (1, -1):
        edges[s] = [(-s, 2*s)]
        edges[2*s] = [(-s, 3*s)]
        edges[3*s] = [(0, s), (-s, 0)]
    cur = Counter({(0, ()): 1})
    for i in range(20, -1, -1):
        after = Counter()
        for (state, support), count in cur.items():
            for digit, nxt in edges[state]:
                new = support + (i,) if digit else support
                after[nxt, new] += count
        cur = after
    assert cur[0, ()] == 1
    x = F("0.199")
    upper = (1+2*x**4/(1-x*x))**18 * (1+2*x**3/(1-x*x)) - 1
    total, words = F(0), 0
    eta = [F(0)]*21
    for (state, support), count in cur.items():
        if abs(state) in (0, 3) and support:
            k = len(support)
            assert k >= 3
            words += count
            total += count*x**k
            for i in support:
                eta[i] += count*x**(k-2)/k
    assert 0 < total == sum(eta)*x**2 <= upper < F(".081")
    assert max(eta)*x*x <= upper/3
    assert sum(eta)/21/(1-upper/3) < F(".101")
    # 第 6 节其余有理常数的比较。
    low, high = F("1.8392"), F("1.8393")
    assert low**-9/(low-1) < F(".005")
    assert low*(low-1)-F(".005") > F("1.5")
    assert 1/(low-1) < F("1.192")
    assert 1/(low*(low-1)) < F(".649")
    assert high**-3-1+high < low**3
    assert 4*x*x < 9*(1-x*x)*F(".136")**2
    gain = F(21, 22)*(2*F(".000210")-F("1.237")*F(".000145")-F(".000007"))
    assert gain > F(".000222") > F(".000220") > F(".000216")
    assert F(".000216")-F(".0002094") == F(".0000066")
    print("21 digits, nonzero accepted words", words, "and rational margins checked")


def certificate():
    # 用固定摘要约束所运行的文件，拒绝在禁用断言时继续。
    program = (SOURCE / "verification/verify_degree31.py").read_bytes()
    if sha256(program).hexdigest() != SHA:
        raise ValueError("Unexpected certificate program")
    centers = literal_eval(re.search(rb"(?ms)^ROOT_CENTERS = (\[.*?^\])",
                                     program).group(1).decode())
    assert len(centers) == 16 and centers[0][1] == 0
    docs = [(d / "certificate.tex").read_text(encoding="utf8")
            for d in (SOURCE/"build", TARGET)]
    for tex in docs:
        table = tex.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
        assert [(int(x), int(y)) for x, y in re.findall(
            r"(?m)^\s*(-?\d+)\s*&\s*(-?\d+)", table)] == centers
    with TemporaryDirectory() as temp:
        p = Path(temp)/"verify_degree31.py"
        p.write_bytes(program)
        result = subprocess.run([sys.executable, "-I", "-B", str(p)], cwd=temp,
                                check=True, timeout=600, capture_output=True, text=True)
    out = result.stdout.strip()
    assert out.endswith("PASS: all degree-31 finite arithmetic checks passed.")
    assert "31 disjoint disks" in out and "through k=2000/2000" in out
    assert out + "\n" == Path(__file__).with_name("finite.log.txt").read_text(encoding="utf8")
    # 比对附录 (A.17)、(A.23) 与原程序输出的全部九个整数，按原顺序。
    prefixes = ("nonzero variable", "total absolute", "small absolute",
                "correlation numerator", "variance numerator", "big Gram numerator",
                "anisotropy factor")
    v = [n for line in out.splitlines() if line.startswith(prefixes)
         for n in re.findall(r"-?\d+", line.split(": ", 1)[1])]
    assert len(v) == 9 and v[0] == "753"
    for tex in docs:
        for label, values in (("exact-output", v[:6]), ("B-output", v[6:])):
            block = tex.split(r"\label{cert:" + label + "}", 1)[1].split(r"\end{equation}", 1)[0]
            assert re.findall(r"-?\d{3,}", block) == values
    print(out.splitlines()[-1], "16 centers and nine output integers matched.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    pattern_cost()
    certificate()
