"""Regression tests for the paired text and math checks on the arithmetic tensor curve papers."""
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


class TestArithmeticVolumes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.en = P / "original/0789"
        cls.zh = P / "translated/0789"
        source, cls.digest = structure.read(cls.en / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(cls.zh / "main.tex")[0]

    def test_accepted_text(self):
        comparison = structure.compare(self.en, self.zh)
        self.assertTrue(comparison["ok"], comparison["errors"])
        expected = {"blocks": 526, "inline": 2851, "display": 200, "labels": 129,
                    "references": 246, "bibitems": 94, "nodes": 0, "citations": 196,
                    "env": 339, "structural_commands": 206, "annotated_math": 8}
        for key, value in expected.items():
            self.assertEqual(comparison["counts"][key], value)

    def test_volume_formulae_and_notes(self):
        for src, dst in (
            (r"b(A)=\frac{L^*(A,1)}{P_A\det(-H_A)}", r"b(A)=\frac{L^*(A,1)}{P_A\det(H_A)}"),
            (r"\frac{b_+-b_-}2\,t", r"\frac{b_++b_-}2\,t"),
            (r"\#A^\vee(\Q)_{\rm tors}", r"\#A(\Q)_{\rm tors}"),
            (r"5-4t", r"5+4t"),
            (r"\text{偶}", r"\text{奇}"),
            (r"\text{生成 }\Delta_{\Q,S}", r"\text{属于 }\Delta_{\Q,S}"),
            ("推论~18.10和命题~19.3", "推论~18.11和命题~19.3"),
            ("编号据 arXiv:2206.09874v3。", "编号据 arXiv:2206.09874v1。"),
            (r"译名《\(K\) 理论与稳定代数》。", r"译名《\(K\) 理论》。"),
            ("5--60,", "5--59,"),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                front, body = self.translation.replace(src, dst, 1).split(structure.MARKER)
                with self.assertRaises(ValueError):
                    tensor_curve.prepare(self.preamble, self.body, front, body, 789, self.digest)

    def test_sha_glyph_and_unicode(self):
        self.assertIn(r'\DeclareMathSymbol{\Sha}{\mathord}{wncyr}{"58}', self.translation)
        self.assertIn(r"\let\ShaGlyph\Sha", self.translation)
        self.assertIn(r"/ActualText <FEFF0428> >> BDC}\ShaGlyph\special{pdf:literal direct EMC}",
                      self.translation)

    def test_volume_environments(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{whole:rows}", r"\label{whole:vector}"),
                (r"\eqref{whole:rows}", r"\eqref{whole:vector}"),
                (r"\begin{proof}", r"\begin{example}"),
                (r"\begin{proposition}", r"\begin{corollary}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(self.en, target)["ok"])


class TestHiggsConnections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.en = P / "original/0782"
        cls.zh = P / "translated/0782"
        source, cls.digest = structure.read(cls.en / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(cls.zh / "main.tex")[0]

    def test_accepted_text(self):
        comparison = structure.compare(self.en, self.zh)
        self.assertTrue(comparison["ok"], comparison["errors"])
        expected = {"blocks": 440, "inline": 2354, "display": 189, "labels": 157,
                    "references": 275, "bibitems": 49, "nodes": 8, "citations": 119,
                    "env": 385, "tikz_geometry": 1}
        for key, value in expected.items():
            self.assertEqual(comparison["counts"][key], value)

    def test_higgs_formulae_and_notes(self):
        for src, dst in (
            (r"=-\sum_{v\in\Sigma} d_v", r"=+\sum_{v\in\Sigma} d_v"),
            (r"\frac{(r+1)!}{(r-j)!}", r"\frac{r!}{(r-j)!}"),
            (r"[N_0^-,\Delta]=0", r"[N_0,\Delta]=0"),
            (r"-\dim\Hom_{\cC_F}(\ind,M)", r"+\dim\Hom_{\cC_F}(\ind,M)"),
            (r"\text{厚}", r"\text{thick}"),
            (r"\text{带标记的轨道}", r"\text{轨道}"),
            (r"\draw[->] (A) -- (L)", r"\draw[<-] (A) -- (L)"),
            ("命题~2.1 之前及第~20 节中", "命题~2.1 之前及第~21 节中"),
            ("编号据 arXiv:1912.02167v2。", "编号据 arXiv:1912.02167v1。"),
            ("译名《Higgs 丛与局部系统》。", "译名《Higgs 丛》。"),
            ("451--491.", "451--490."),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                front, body = self.translation.replace(src, dst, 1).split(structure.MARKER)
                with self.assertRaises(ValueError):
                    tensor_curve.prepare(self.preamble, self.body, front, body, 782, self.digest)

    def test_higgs_environments(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{monodromy:evaluation}", r"\label{monodromy:action}"),
                (r"\eqref{monodromy:evaluation}", r"\eqref{monodromy:action}"),
                (r"\begin{proof}", r"\begin{example}"),
                (r"\begin{proposition}", r"\begin{corollary}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(self.en, target)["ok"])


class TestCanonicalLanglandsGroup(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.en = P / "original/0784"
        cls.zh = P / "translated/0784"
        source, cls.digest = structure.read(cls.en / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(cls.zh / "main.tex")[0]

    def test_accepted_text(self):
        comparison = structure.compare(self.en, self.zh)
        self.assertTrue(comparison["ok"], comparison["errors"])
        expected = {"blocks": 473, "inline": 2504, "display": 94, "labels": 101,
                    "references": 253, "bibitems": 55, "nodes": 0, "citations": 122,
                    "env": 295, "tikz_geometry": 0}
        for key, value in expected.items():
            self.assertEqual(comparison["counts"][key], value)

    def test_langlands_formulae_and_notes(self):
        for src, dst in (
            ("M_{E'}-M_E=l m_1", "M_{E'}+M_E=l m_1"),
            (r"\tau^l=1", r"\tau^l=-1"),
            (r"P_{V^\vee}^{\mathsf t}=P_V", r"P_{V^\vee}^{\mathsf t}=P_V^{-1}"),
            (r"A_2^{-1}u_{p,\widehat V}A_1", r"A_1^{-1}u_{p,\widehat V}A_2"),
            ("{为实地方}", "{为复地方}"),
            ("第~174 页，(15)]{hDeninger}", "第~174 页，(16)]{hDeninger}"),
            ("arXiv:1806.06316v6。", "arXiv:1806.06316v5。"),
            ("译名《反酉表示与模理论》。", "译名《反酉表示》。"),
            ("291--362.", "291--363."),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                front, body = self.translation.replace(src, dst, 1).split(structure.MARKER)
                with self.assertRaises(ValueError):
                    tensor_curve.prepare(self.preamble, self.body, front, body, 784, self.digest)

    def test_langlands_environments(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{strict:difference}", r"\label{strict:cyclic}"),
                (r"\eqref{strict:difference}", r"\eqref{strict:cyclic}"),
                (r"\begin{proof}", r"\begin{example}"),
                (r"\begin{proposition}", r"\begin{corollary}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(self.en, target)["ok"])


class TestIteratedEllipticExtensions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.en = P / "original/0796"
        cls.zh = P / "translated/0796"
        source, cls.digest = structure.read(cls.en / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(cls.zh / "main.tex")[0]

    def test_accepted_text(self):
        comparison = structure.compare(self.en, self.zh)
        self.assertTrue(comparison["ok"], comparison["errors"])
        expected = {"blocks": 360, "inline": 1447, "display": 89, "labels": 80,
                    "references": 168, "bibitems": 56, "nodes": 14, "citations": 157,
                    "env": 209, "tikz_geometry": 2}
        for key, value in expected.items():
            self.assertEqual(comparison["counts"][key], value)

    def test_elliptic_formulae_and_notes(self):
        for src, dst in (
            (r"\pi_E([0]-[P])", r"\pi_E([P]-[0])"), ("X_b X_a", "X_a X_b"),
            (r"N_2(z^2)=2zt", r"N_2(z^2)=zt"), ("4+2r", "4-2r"),
            ("{直接扩张}", "{相继扩张}"), ("{ 在 }\\Q\\text{ 上不同源}", "{ 在 }\\Q\\text{ 上同源}"),
            ("定理~3--4]{hFaltings83}", "定理~3]{hFaltings83}"),
            ("MPI/94-38。", "MPI/94-39。"), ("译名《", "《"), ("第 381 页。", "第 380 页。"),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                front, body = self.translation.replace(src, dst, 1).split(structure.MARKER)
                with self.assertRaises(ValueError):
                    tensor_curve.prepare(self.preamble, self.body, front, body, 796, self.digest)

    def test_elliptic_environments(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{points:row}", r"\label{points:column}"),
                (r"\eqref{points:row}", r"\eqref{points:column}"),
                (r"\begin{proof}", r"\begin{example}"),
                (r"\begin{proposition}", r"\begin{corollary}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(self.en, target)["ok"])


class TestSpectralFlow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.en = P / "original/0798"
        cls.zh = P / "translated/0798"
        source, cls.digest = structure.read(cls.en / "paper.tex")
        cls.preamble, cls.body = source.split(structure.MARKER)
        cls.translation = structure.read(cls.zh / "main.tex")[0]

    def test_accepted_text(self):
        comparison = structure.compare(self.en, self.zh)
        self.assertTrue(comparison["ok"], comparison["errors"])
        expected = {"blocks": 536, "inline": 2819, "display": 223, "labels": 193,
                    "references": 379, "bibitems": 62, "nodes": 11, "citations": 129,
                    "env": 429, "structural_commands": 164, "annotated_math": 7, "tikz_geometry": 1}
        for key, value in expected.items():
            self.assertEqual(comparison["counts"][key], value)

    def test_spectral_formulae_and_notes(self):
        for src, dst in (
            (r"\tr_\infty[d_T]=-1", r"\tr_\infty[d_T]=1"),
            (r"=-S(x,y).", r"=S(x,y)."),
            (r"s^2+a_k^2u^2", r"s^2-a_k^2u^2"),
            (r"(-s_j(u)).\notag", r"(s_j(u)).\notag"),
            (r"\frac{z-t}{2\pi}", r"\frac{z+t}{2\pi}"),
            (r"\#\Sha(J/\Q)", r"\#\Sha(J/\R)"),
            (r"\text{剪切}", r"\text{互换}"),
            (r"\text{对每个 }j", r"\text{对某个 }j"),
            (r"\node at (8.50,1.97) {高度份额};", r"\node at (8.50,1.97) {高度};"),
            (r"(3.73,-1.23)", r"(3.73,1.23)"),
            (r"\tfrac12\sin^2\varphi", r"\tfrac12\cos^2\varphi"),
            ("定理~3--4]{hFaltings83}", "定理~3--5]{hFaltings83}"),
            ("作者原稿第~6 页", "作者原稿第~8 页"),
            ("译名《高度配对与邻近循环》。", "译名《高度配对》。"),
            ("编号据 arXiv:1302.4618v3。", "编号据 arXiv:1302.4618v1。"),
        ):
            with self.subTest(src=src):
                self.assertIn(src, self.translation)
                front, body = self.translation.replace(src, dst, 1).split(structure.MARKER)
                with self.assertRaises(ValueError):
                    tensor_curve.prepare(self.preamble, self.body, front, body, 798, self.digest)

    def test_sha_glyph_and_unicode(self):
        self.assertIn(r'\DeclareMathSymbol{\Sha}{\mathord}{wncyr}{"58}', self.translation)
        self.assertIn(r"\let\ShaGlyph\Sha", self.translation)
        self.assertIn(r"/ActualText <FEFF0428> >> BDC}\ShaGlyph\special{pdf:literal direct EMC}",
                      self.translation)

    def test_spectral_environments(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp)
            for src, dst in (
                (r"\label{points:trace}", r"\label{points:inner}"),
                (r"\eqref{points:trace}", r"\eqref{points:inner}"),
                (r"\begin{proof}", r"\begin{example}"),
                (r"\begin{proposition}", r"\begin{corollary}"),
            ):
                with self.subTest(src=src):
                    self.assertIn(src, self.translation)
                    (target / "main.tex").write_bytes(self.translation.replace(src, dst, 1).encode())
                    self.assertFalse(structure.compare(self.en, target)["ok"])


class TestParallelRanges(unittest.TestCase):
    def test_files(self):
        for n, count, bib in ((782, 385, 49), (784, 412, 55), (789, 426, 94),
                              (796, 298, 56), (798, 468, 62), (804, 269, 31)):
            with self.subTest(n=n):
                src = (P / f"original/{n:04d}/paper.tex").read_text(encoding="utf-8")
                zh = (P / f"translated/{n:04d}/main.tex").read_text(encoding="utf-8")
                tsv = tensor_curve.coverage(src, zh)
                self.assertEqual(tsv.count("body-"), count)
                self.assertEqual(tsv.count("bib-"), bib)
                self.assertEqual((P / f"qa/{n:04d}/coverage.tsv").read_bytes(), tsv.encode())
                self.assertIn(r"\label{sec:intro}", zh[:12000])
                changed = zh.replace(r"\label{sec:intro}", "\\label{sec:intro}\n\n多余段落", 1)
                with self.assertRaises(ValueError):
                    tensor_curve.coverage(src, changed)
                with self.assertRaises(ValueError):
                    tensor_curve.coverage(src, zh.replace(r"\label{sec:intro}", "", 1))


if __name__ == "__main__":
    unittest.main()
