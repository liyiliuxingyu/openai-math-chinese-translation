"""Regression tests for the paired text and math checks on XXIV."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import structure
import tensor_curve


P = Path(__file__).resolve().parents[1] / "paper_updates"
EN = P / "original/0804"
ZH = P / "translated/0804"


class TestTensorCurve(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source, cls.digest = structure.read(EN / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(ZH / "main.tex")[0]

    def compare(self, translation):
        front, body = translation.split(structure.MARKER)
        return tensor_curve.prepare(self.preamble, self.body, front, body, 804, self.digest)

    def test_accepted_text(self):
        self.compare(self.translation)
        comparison = structure.compare(EN, ZH)
        self.assertTrue(comparison["ok"], comparison["errors"])
        for k, n in {"blocks": 306, "labels": 63, "citations": 122, "bibitems": 31,
                     "references": 165, "tikz_geometry": 2}.items():
            self.assertEqual(comparison["counts"][k], n)

    def test_sign_figure_and_citations(self):
        for src, dst in (
            ("248^2-249", "248^2+249"), (r"\phi_{\sigma_v}", r"\phi_{\pi_v}"),
            ("{所求扩张}", "{循环扩张}"), ("{删去的节点}", "{所有节点}"),
            ("问题~4 和~5", "问题~4 和~6"), ("#page=50", "#page=51"),
            ("译名《", "《"), ("10.1073/pnas", "10.1072/pnas"),
            ("Claude Chevalley", "Claude Chévalley"), (r"\newcommand{\printedtitle}", r"\newcommand{\titleB}"),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                with self.assertRaises(ValueError):
                    self.compare(self.translation.replace(src, dst, 1))

    def test_label_and_proof_corruption(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{intro:main}", r"\label{intro:wrong}"),
                (r"\ref{intro:main}", r"\ref{intro:wrong}"),
                (r"\begin{proof}", r"\begin{remark}"),
                (r"\begin{lemma}", r"\begin{theorem}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(EN, target)["ok"])


if __name__ == "__main__":
    unittest.main()
