"""Small regression cases for the parallel manuscript checker."""
import unittest
from structure import features


class TableChecks(unittest.TestCase):
    def test_chinese_word_order(self):
        a = r"\begin{tabular}{cc} F & degree $n$ over $X$ \\ \end{tabular}"
        b = r"\begin{tabular}{cc} F & 在 $X$ 上次数为 $n$ \\ \end{tabular}"
        self.assertEqual(features(a), features(b))

    def test_moved_minus(self):
        a = r"\begin{tabular}{cc} A & $-x$ \\ B & $x$ \end{tabular}"
        b = r"\begin{tabular}{cc} A & $x$ \\ B & $-x$ \end{tabular}"
        self.assertNotEqual(features(a), features(b))

    def test_moved_reference(self):
        a = r"\begin{tabular}{ll}\ref{eq:one} & \ref{eq:two}\\ \end{tabular}"
        b = r"\begin{tabular}{ll}\ref{eq:two} & \ref{eq:one}\\ \end{tabular}"
        self.assertNotEqual(features(a), features(b))

    def test_hyphen_does_not_hide_minus(self):
        a = r"\[ -w \text{for all integral one-parameter subgroups }\lambda \]"
        b = r"\[ -w \text{对所有整单参数子群 }\lambda \]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("-w", "w")))


if __name__ == "__main__":
    unittest.main()
