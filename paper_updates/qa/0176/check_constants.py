"""按原文第 1、4 节用有理数核对单纯形常数。"""
from fractions import Fraction
from math import comb, factorial


def c(d):
    return Fraction((d + 1) * d**d, factorial(d))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    numerator = 121 * comb(20, 10)
    denominator = 21 * 2**20
    assert comb(20, 10) == 184756
    assert (numerator, denominator) == (22355476, 22020096)
    assert numerator - denominator == 335380
    assert c(10) == Fraction(17187500, 567)
    assert c(10)**2 / c(20) == Fraction(numerator, denominator) > 1
    assert c(10) / Fraction(11, 4)**10 == Fraction(1638400000000, 1336956340797) > 1
    print("Exact comparisons passed.")
