"""Small regression cases for the parallel manuscript checker."""
import unittest
from structure import features, doubled_comparison, manuscript_title, paragraphs, preamble, tikz_prose


class RecoveryChecks(unittest.TestCase):
    def test_lfunctions_equations_and_sources(self):
        from synthetic_lfunctions import (event_rows, translate_markers, LINKS,
                                         LOCATORS, FIGURE_TEXT, PREDICATES)
        self.assertEqual(tuple(map(len, (LINKS, LOCATORS, FIGURE_TEXT, PREDICATES))),
                         (5, 595, 25, 71))
        a = (r"\cite[Theorem~1.1]{II}\inPeriods{theorem}{2.8}\inBSD{theorem}{8.1}"
             r"\[a+u=\text{subsum}\]\begin{tikzpicture}\node at (8,0) {One pole};\end{tikzpicture}")
        b = (r"\cite[定理~1.1]{II}\inPeriods{theorem}{2.8}\inBSD{theorem}{8.1}"
             r"\[a+u=\text{子和}\]\begin{tikzpicture}\node at (8,0) {一个极点};\end{tikzpicture}")
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for old, new in (("Periods", "Construction"), ("8.1", "8.2"), ("一个极点", "两个极点"),
                         ("定理", "引理"), ("a+u", "a-u"), ("子和", "和"), ("8,0", "8,1")):
            self.assertNotEqual(event_rows(b.replace(old, new)), event_rows(b))
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            translate_markers(r"\cite[Theorem~999999]{II}")

    def test_lfunctions_link_order(self):
        from synthetic_lfunctions import event_rows
        a = r"若一个\hyperref[def:chart]{右子坐标图}与 $\Sigma$ 不交"
        b = r"与 $\Sigma$ 不交的\hyperref[def:chart]{右子坐标图}"
        self.assertNotEqual(event_rows(a), event_rows(b))
        self.assertNotEqual(event_rows(a), event_rows(a.replace("chart", "chart2")))

    def test_lfunctions_companion_order(self):
        import re
        from collections import Counter
        from check import ROOT, read
        def entries(name):
            body = read(ROOT / name).split(r"\begin{document}")[1]
            return re.findall(r"\\in(Construction|Comparison|Periods|Elliptic|BSD)\{([^{}]+)\}\{([^{}]+)\}", body)
        source = entries("original/0762/build/main.tex")
        self.assertEqual(Counter(k for k, _, _ in source),
                         dict(Construction=3, Comparison=2, Periods=19, Elliptic=18, BSD=9))
        self.assertEqual(len(set(source)), 29)
        self.assertEqual(source, entries("translated/0762/main.tex"))

    def test_lfunctions_bibliography_and_proceedings(self):
        from check import ROOT, read
        from synthetic_lfunctions import verify_titles
        a = read(ROOT / "original/0762/build/main.tex")
        b = read(ROOT / "translated/0762/main.tex")
        a = a.replace("Other references", "其他参考文献")
        b = b.replace("\\par}\n\\nopagebreak[4]\n译名《", "\\par}\n译名《")
        verify_titles(a, b)
        for old, new in (("载于《", "另见《"), ("译名《", "《"), (r"\bibitem{MillerBSD}", r"\bibitem{Miller}"),
                         ("椭圆曲线札记 I", "Notes I"), ("$L^p$ 界", "$L^q$ 界"),
                         ("第 2 版。", "第 2 版。$x$"), ("论文集预印本。", r"\input{foo}"),
                         ("arXiv:2302.07073v2", "arXiv:2302.07073v3")):
            self.assertIn(old, b)
            with self.subTest(old=old), self.assertRaises(ValueError):
                verify_titles(a, b.replace(old, new, 1))

    def test_lfunctions_index_labels(self):
        from check import ROOT, read
        from synthetic_lfunctions import index_titles, index_targets, check_index
        src = read(ROOT / "translated/0762/main.tex")
        index_titles(src)
        index_targets(src)
        with self.assertRaisesRegex(ValueError, "index"):
            index_titles(src.replace(r"\ixterm{零点的纵坐标}", r"\ixterm{zero ordinates}"))
        pair = r"\ixpair{def:pool}{hd:descent}"
        self.assertIn(pair, src)
        with self.assertRaisesRegex(ValueError, "index"):
            index_targets(src.replace(pair, r"\ixpair{def:pool}{unknown}"))
        with self.assertRaisesRegex(ValueError, "index"):
            check_index(src, src.replace(pair, r"\ixpair{hd:descent}{def:pool}"))

    def test_lfunctions_aux_type_and_original_digest(self):
        from check import compare_indexes
        spec = dict(numbered_labels=2, bibcite_count=0)
        a = ({"ad:box": "8.9", "ad:box@cref": "[definition][9][8]8.9"}, {})
        b = ({"ad:box": "8.9", "ad:box@cref": "[theorem][9][8]8.9"}, {})
        with self.assertRaisesRegex(ValueError, "ad:box@cref"):
            compare_indexes(762, a, b, spec)
        with self.assertRaisesRegex(ValueError, "原版"):
            compare_indexes(762, a, a, spec)

    def test_lfunctions_pinned_url_and_counters(self):
        from check import ROOT
        from structure import read, MARKER
        from synthetic_lfunctions import prepare
        pa, a = read(ROOT / "original/0762/build/main.tex")[0].split(MARKER)
        pb, b = read(ROOT / "translated/0762/main.tex")[0].split(MARKER)
        for old, new in (("nameddest=", ""), ("{secnumdepth}{3}", "{secnumdepth}{2}"),
                         ("{equation}{section}", "{equation}{part}"),
                         ("{rsfs}", "{mathrsfs}"), ("{theorem}{#1}", "{theorem}{lemma}")):
            with self.assertRaises(ValueError):
                prepare(pa, a, pb.replace(old, new), b)

    def test_periods_reference_types_and_companions(self):
        from synthetic_periods import event_rows, translate_markers
        a = r"\cite[Theorem~1.1]{II}\inComparison{theorem}{2.8}\inLFunctions{theorem}{8.1}"
        b = r"\cite[定理~1.1]{II}\inComparison{theorem}{2.8}\inLFunctions{theorem}{8.1}"
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for bad in (b.replace("Comparison", "Construction"), b.replace("{2.8}", "{2.9}"),
                    b.replace("定理", "引理"), b.replace("{theorem}", "{lemma}")):
            self.assertNotEqual(event_rows(bad), event_rows(b))
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            translate_markers(r"\cite[Theorem~999999]{II}")

    def test_periods_math_and_caption_text(self):
        from synthetic_periods import event_rows, translate_markers
        a = (r"\[u=\text{transport on }xy\]"
             r"\begin{tikzpicture}\node {polarization and rotation};\end{tikzpicture}")
        b = (r"\[u=xy\text{ 上的传输}\]"
             r"\begin{tikzpicture}\node {极化与旋转};\end{tikzpicture}")
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for bad in (b.replace("极化", "极点"), b.replace("xy", "yx"),
                    b.replace("u=", "u<"), b.replace("node", "coordinate")):
            self.assertNotEqual(event_rows(bad), event_rows(b))

    def test_periods_index_symbol_and_grouping(self):
        from check import ROOT, read
        from synthetic_periods import index_titles, index_targets, check_index
        src = read(ROOT / "translated/0760/main.tex")
        index_titles(src)
        index_targets(src)
        entries = src[src.index(r"\ixhead{A}"):]
        symbol = r"$J_P(Y)$"
        for old, new in ((symbol, "$A$"), ("叶的激活", "activation of a leaf"),
                         (r"\ixparent{", r"\ixterm{")):
            with self.assertRaisesRegex(ValueError, "index"):
                index_titles(entries.replace(old, new, 1))
        pair = r"\ixpair{main:decomposition}{vol:potentials}"
        with self.assertRaisesRegex(ValueError, "index"):
            index_targets(src.replace(pair, r"\ixpair{main:decomposition}{unknown}"))
        with self.assertRaisesRegex(ValueError, "index"):
            check_index(src, src.replace(pair, r"\ixpair{vol:potentials}{main:decomposition}"))

    def test_periods_index_table(self):
        self.check_index_table("0760", 375)

    def test_lfunctions_index_table(self):
        self.check_index_table("0762", 252)

    def check_index_table(self, numstr, size):
        import csv
        import re
        from check import ROOT, read
        def entries(path):
            group = None
            for i, line in enumerate(read(ROOT / path).splitlines(), 1):
                if line.startswith(r"\ixhead{"):
                    group = line[8:-1]
                elif line.startswith((r"\ixparent{", r"\ixterm{", r"\ixsubterm{")):
                    for entry in re.split(r"(?=\\ix(?:parent|term|subterm)\{)", line)[1:]:
                        yield i, group, entry
        rows = list(csv.DictReader(read(ROOT / f"qa/{numstr}/index-terms.tsv").splitlines(), delimiter="\t"))
        self.assertEqual(len(rows), size)
        for name, language in ((f"original/{numstr}/build/main.tex", "en"), (f"translated/{numstr}/main.tex", "zh")):
            for row, (num, group, line) in zip(rows, entries(name), strict=True):
                if language == "en":
                    self.assertEqual(int(row["line"]), num)
                self.assertEqual(row["group"], group)
                suffix = "" if row["targets"] == "-" else "{" + row["targets"] + "}"
                self.assertEqual(r"\ix" + row["kind"] + "{" + row[language] + "}" + suffix, line)

    def test_periods_bibliography_and_proceedings(self):
        from check import ROOT, read
        from synthetic_periods import verify_titles
        a = read(ROOT / "original/0760/build/main.tex").split(r"\begin{thebibliography}")[1]
        b = read(ROOT / "translated/0760/main.tex").split(r"\begin{thebibliography}")[1]
        start = r"\begin{thebibliography}"
        # Drop only the reviewed headings and ctexart page-break guards.
        a = a.replace("Other references", "其他参考文献")
        b = b.replace("\\par}\n\\nopagebreak[4]\n译名《", "\\par}\n译名《")
        verify_titles(start + a, start + b)
        for bad in (b.replace("载于《", "另见《", 1), b.replace("译名《", "《", 1),
                    b.replace("{KolStructure}", "{Other}"), b.replace("椭圆曲线札记 I", "Notes I", 1),
                    b.replace("进稠密性", "进稠密性 $x$"), b.replace("$K$ 理论之书", "$L$ 理论之书"),
                    b.replace("arithmet", "arithmEt", 1)):
            with self.assertRaises(ValueError):
                verify_titles(start + a, start + bad)

    def test_periods_links_and_reference_inside_display(self):
        from synthetic_periods import BODY_LINKS, LINKS, PREDICATES, LOCATORS, translate_markers
        self.assertEqual(tuple(map(len, (BODY_LINKS, LINKS, PREDICATES, LOCATORS))), (13, 5, 177, 477))
        for a, b in BODY_LINKS.items():
            self.assertEqual(translate_markers(a), b)
            self.assertEqual(a.split("}")[0], b.split("}")[0])
        self.assertEqual(translate_markers(r"\text{(\cite[Definition~55.5]{III}).}"),
                         r"\text{（\cite[定义~55.5]{III}）.}")

    def test_periods_aux_type_and_original_digest(self):
        from check import compare_indexes
        spec = dict(numbered_labels=2, bibcite_count=0)
        a = ({"ad:box": "8.9", "ad:box@cref": "[definition][9][8]8.9"}, {})
        b = ({"ad:box": "8.9", "ad:box@cref": "[theorem][9][8]8.9"}, {})
        with self.assertRaisesRegex(ValueError, "ad:box@cref"):
            compare_indexes(760, a, b, spec)
        with self.assertRaisesRegex(ValueError, "原版"):
            compare_indexes(760, a, a, spec)

    def test_periods_pinned_url_and_counters(self):
        from check import ROOT
        from structure import read, MARKER
        from synthetic_periods import prepare
        pa, a = read(ROOT / "original/0760/build/main.tex")[0].split(MARKER)
        pb, b = read(ROOT / "translated/0760/main.tex")[0].split(MARKER)
        for old, new in (("nameddest=", ""), ("{secnumdepth}{3}", "{secnumdepth}{2}"),
                         ("{equation}{section}", "{equation}{part}"),
                         ("{rsfs}", "{mathrsfs}"), ("{theorem}{#1}", "{theorem}{lemma}")):
            with self.assertRaises(ValueError):
                prepare(pa, a, pb.replace(old, new), b)

    def test_galois_reference_types_and_companions(self):
        from synthetic_galois import event_rows, translate_markers
        a = r"\cite[Theorem~1.1]{II}\inPeriods{theorem}{2.8}\inLFunctions{theorem}{8.1}"
        b = r"\cite[定理~1.1]{II}\inPeriods{theorem}{2.8}\inLFunctions{theorem}{8.1}"
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for bad in (b.replace("Periods", "Construction"), b.replace("{2.8}", "{2.9}"),
                    b.replace("定理", "引理"), b.replace("{theorem}", "{lemma}")):
            self.assertNotEqual(event_rows(bad), event_rows(b))
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            translate_markers(r"\cite[Theorem~999999]{II}")

    def test_galois_math_and_caption_text(self):
        from synthetic_galois import event_rows, translate_markers
        a = (r"\[u=\text{width of edge }e\]"
             r"\begin{tikzpicture}\node {cyclic shift only};\end{tikzpicture}")
        b = (r"\[u=\text{边 }e\text{ 的宽度}\]"
             r"\begin{tikzpicture}\node {仅见于循环移位};\end{tikzpicture}")
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for bad in (b.replace("仅见于循环", "仅见于截断"), b.replace("}e", "}f"),
                    b.replace("u=", "u<"), b.replace("node", "coordinate")):
            self.assertNotEqual(event_rows(bad), event_rows(b))

    def test_galois_index_symbol_and_grouping(self):
        from check import ROOT, read
        from synthetic_galois import index_titles, index_targets, check_index
        src = read(ROOT / "translated/0759/main.tex")
        index_titles(src)
        index_targets(src)
        entries = src[src.index(r"\ixhead{A}"):]
        symbol = r"$A_{\mathrm{inf}}$"
        for old, new in ((symbol, "$A$"), ("绝对复形", "absolute complex"),
                         (r"\ixparent{", r"\ixterm{")):
            with self.assertRaisesRegex(ValueError, "index"):
                index_titles(entries.replace(old, new, 1))
        pair = r"\ixpair{cl:264}{cl:265}"
        with self.assertRaisesRegex(ValueError, "index"):
            index_targets(src.replace(pair, r"\ixpair{cl:264}{unknown}"))
        with self.assertRaisesRegex(ValueError, "index"):
            check_index(src, src.replace(pair, r"\ixpair{cl:265}{cl:264}"))

    def test_galois_index_table(self):
        import csv
        from check import ROOT, read
        def entries(path):
            group = None
            for i, line in enumerate(read(ROOT / path).splitlines(), 1):
                if line.startswith(r"\ixhead{"):
                    group = line[8:-1]
                elif line.startswith((r"\ixparent{", r"\ixterm{", r"\ixsubterm{")):
                    yield i, group, line
        rows = list(csv.DictReader(read(ROOT / "qa/0759/index-terms.tsv").splitlines(), delimiter="\t"))
        self.assertEqual(len(rows), 320)
        for name, language in (("original/0759/build/main.tex", "en"), ("translated/0759/main.tex", "zh")):
            for row, (num, group, line) in zip(rows, entries(name), strict=True):
                if language == "en":
                    self.assertEqual(int(row["line"]), num)
                self.assertEqual(row["group"], group)
                suffix = "" if row["targets"] == "-" else "{" + row["targets"] + "}"
                self.assertEqual(r"\ix" + row["kind"] + "{" + row[language] + "}" + suffix, line)

    def test_galois_bibliography_and_proceedings(self):
        from check import ROOT, read
        from synthetic_galois import verify_titles
        a = read(ROOT / "original/0759/build/main.tex").split(r"\begin{thebibliography}")[1]
        b = read(ROOT / "translated/0759/main.tex").split(r"\begin{thebibliography}")[1]
        start = r"\begin{thebibliography}"
        # Drop only the reviewed headings and ctexart page-break guards.
        a = a.replace("Other references", "其他参考文献")
        b = b.replace("\\par}\n\\nopagebreak[4]\n译名《", "\\par}\n译名《")
        verify_titles(start + a, start + b)
        for bad in (b.replace("载于《", "另见《", 1), b.replace("译名《", "《", 1),
                    b.replace("{KolES}", "{Other}"), b.replace("Euler 系统", "Euler system", 1)):
            with self.assertRaises(ValueError):
                verify_titles(start + a, start + bad)

    def test_galois_aux_type_and_original_digest(self):
        from check import compare_indexes
        spec = dict(numbered_labels=2, bibcite_count=0)
        a = ({"ad:box": "8.9", "ad:box@cref": "[definition][9][8]8.9"}, {})
        b = ({"ad:box": "8.9", "ad:box@cref": "[theorem][9][8]8.9"}, {})
        with self.assertRaisesRegex(ValueError, "ad:box@cref"):
            compare_indexes(759, a, b, spec)
        with self.assertRaisesRegex(ValueError, "原版"):
            compare_indexes(759, a, a, spec)

    def test_galois_pinned_url_and_counters(self):
        from check import ROOT
        from structure import read, MARKER
        from synthetic_galois import prepare
        pa, a = read(ROOT / "original/0759/build/main.tex")[0].split(MARKER)
        pb, b = read(ROOT / "translated/0759/main.tex")[0].split(MARKER)
        for old, new in (("nameddest=", ""), ("{secnumdepth}{3}", "{secnumdepth}{2}"),
                         ("{equation}{section}", "{equation}{part}"),
                         ("{rsfs}", "{mathrsfs}"), ("{theorem}{#1}", "{theorem}{lemma}")):
            with self.assertRaises(ValueError):
                prepare(pa, a, pb.replace(old, new), b)

    def test_rr_environment_aliases_only_on_exact_source(self):
        from check import rr_scratch_tex, ROOT
        src = (ROOT / "original/0758/build/main.tex").read_bytes()
        tmp = rr_scratch_tex(src)
        header, body = src.split(rb"\begin{document}")
        hooks = b"".join(
            rb"\AtBeginEnvironment{" + name + rb"}{\crefalias{theorem}{" + name + b"}}\n"
            for name in b"lemma proposition corollary definition example remark".split())
        self.assertEqual(tmp, header + hooks + rb"\begin{document}" + body)
        self.assertEqual(rr_scratch_tex(tmp), tmp)
        self.assertEqual(rr_scratch_tex(src + b"%"), src + b"%")

    def test_rr_aux_reject_changed_type_even_if_numbers_agree(self):
        from check import compare_indexes
        spec = dict(numbered_labels=2, bibcite_count=0)
        a = ({"abs:blocks": "15.7", "abs:blocks@cref": "[definition][7][15]15.7"}, {})
        b = ({"abs:blocks": "15.7", "abs:blocks@cref": "[theorem][7][15]15.7"}, {})
        with self.assertRaisesRegex(ValueError, "abs:blocks@cref"):
            compare_indexes(758, a, b, spec)
        with self.assertRaisesRegex(ValueError, "原版"):
            compare_indexes(758, b, b, spec)

    def test_synthetic_rr_loop_labels(self):
        from synthetic_rr import panel_titles
        block = (r"\foreach \panel/\titletext in {0/成对求值,5.5/移动锚点}{"
                 r"\node[text=linkink] at (0,2.26) {\titletext};}")
        self.assertTrue(panel_titles(block))
        for bad in (block.replace("成对求值", "Paired evaluations"), block.replace("5.5/", "6/"),
                    block.replace(r"\titletext};", r"\other};"), block + block):
            self.assertFalse(panel_titles(bad))

    def test_synthetic_rr_arithmetic_reference(self):
        from synthetic_rr import event_rows, translate_markers
        src = r"\cite[Theorem~1.1]{R}\inArtin{thm}{1.1}"
        tr = r"\cite[定理~1.1]{R}\inArtin{thm}{1.1}"
        self.assertEqual(event_rows(translate_markers(src)), event_rows(tr))
        for bad in (tr.replace("1.1}", "1.2}"), tr.replace("{R}", "{H}"), tr.replace("{thm}", "{prop}")):
            self.assertNotEqual(event_rows(bad), event_rows(tr))
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            translate_markers(r"\cite[Theorem~12345]{R}")

    def test_synthetic_rr_in_formula_conditions(self):
        from synthetic_rr import event_rows, translate_markers
        a = r"\[0\le\text{new slack}<2N\epsilon\]"
        b = r"\[0\le\text{新的松弛量}<2N\epsilon\]"
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        for bad in (b.replace("2N", "N"), b.replace("新的松弛量", "熵"), b.replace("<", ">")):
            self.assertNotEqual(event_rows(bad), event_rows(b))

    def test_synthetic_rr_index_titles(self):
        from synthetic_rr import index_titles
        term = "\\ixterm{正本原公式}{\\ixpage{ix:pp}}\n"
        body = "\\ixhead{A}\n" + term * 197 + r"\end{multicols}"
        index_titles(body)
        for bad in (body.replace(term, "", 1), body.replace("正本原公式", "PP formula", 1), body + body):
            with self.assertRaisesRegex(ValueError, "index"):
                index_titles(bad)

    def test_synthetic_rr_index_grouping(self):
        from synthetic_rr import index_targets
        page = r"\ixpage{a}"
        pair = r"\ixpair{b}{c}"
        src = (r"\label{a}\label{b}\label{c}\begin{multicols}{2}"
               + 186 * page + 28 * pair + r"\end{multicols}")
        self.assertEqual(index_targets(src), {"a", "b", "c"})
        for bad in (src.replace(page, "", 1), src.replace(pair, "", 1), src.replace(pair, r"\ixpair{b}{d}", 1)):
            with self.assertRaisesRegex(ValueError, "index"):
                index_targets(bad)

    def test_synthetic_rr_original_title_and_notation(self):
        from synthetic_rr import verify_titles
        start = "\\begin{thebibliography}{BSD}\n"
        line = "\\bibitem{%s} Test $L$.\n"
        en = start + "".join(line % i for i in range(93))
        zh = start + "".join((line % i) + "译名《检验 $L$》。\n" for i in range(93))
        self.assertEqual(verify_titles(en, zh), zh)
        for bad in (zh.replace("检验 $L$", "检验 $H$", 1), zh.replace("Test", "Tests", 1),
                    zh.replace("译名《检验 $L$》。", "", 1), zh.replace("检验", "test", 1)):
            with self.assertRaises(ValueError):
                verify_titles(en, bad)

    def test_equivariant_statement_aliases(self):
        from bsd_equivariant import statement_aliases
        src = (r"\AtBeginEnvironment{#1}{\crefalias{theorem}{#1}}"
               r"\forcsvlist{\reservehead}{theorem,proposition,corollary,lemma,definition,example,remark}")
        statement_aliases(src)
        for bad in (src.replace("}{#1}}", "}{theorem}}"), src.replace("lemma,", ""),
                    src.replace("lemma,", "lemma,lemma,"), src.split(r"\forcsvlist")[0], src + src):
            with self.assertRaises(ValueError):
                statement_aliases(bad)

    def test_aux_number_change(self):
        from check import compare_indexes
        spec = dict(numbered_labels=1, bibcite_count=0)
        a = ({"thm:a@cref": "[theorem][4][]4"}, {})
        b = ({"thm:a@cref": "[theorem][5][]5"}, {})
        compare_indexes(764, a, a, spec)
        with self.assertRaisesRegex(ValueError, r"第 764 篇.*thm:a@cref.*4.*5"):
            compare_indexes(764, a, b, spec)

    def test_aux_missing_citation(self):
        from check import compare_indexes
        spec = dict(numbered_labels=0, bibcite_count=1)
        with self.assertRaisesRegex(ValueError, r"引文.*差异 2.*'I' 英 'Ar'，中 None.*'II' 英 None，中 'S1'"):
            compare_indexes(764, ({}, {"I": "Ar"}), ({}, {"II": "S1"}), spec)

    def test_aux_matching_counts_still_require_record(self):
        from check import compare_indexes
        spec = dict(numbered_labels=1, bibcite_count=2)
        a = ({"x": "1"}, {"I": "Ar"})
        with self.assertRaisesRegex(ValueError, "引文 英 1，中 1，记录 2，差异 0"):
            compare_indexes(764, a, a, spec)

    def test_tensor_price_labels(self):
        from structure import tensor_labels
        en = (r"\text{for all $r$ and all }\hbox{on each pair }"
              r"\begin{tikzpicture}\node at (0,0) {gather $P_t$};\end{tikzpicture}")
        zh = (r"\text{对所有 $r$ 及所有 }\hbox{作用于每一对 }"
              r"\begin{tikzpicture}\node at (0,0) {汇集 $P_t$};\end{tikzpicture}")
        tensor_labels(en, zh)
        for old, new in (("所有", "某个"), ("每一对", "一对"), ("汇集", "分发"), ("P_t", "P_1")):
            with self.assertRaises(ValueError):
                tensor_labels(en, zh.replace(old, new))

    def test_tensor_pivot_rows(self):
        from structure import tensor_labels
        en = (r"\begin{tabular}{ccc}Stage & $Y$ list & $X$ list\\ "
              r"6 & $1-\lambda$ & $1-\lambda$\\ \end{tabular}")
        zh = en.replace("Stage", "阶段").replace("list", "序列")
        tensor_labels(en, zh)
        for old, new in (("6", "5"), ("1-", "1+"), ("$Y$", "$X$")):
            with self.assertRaises(ValueError):
                tensor_labels(en, zh.replace(old, new, 1))

    def test_superstring_layer_labels(self):
        from structure import superstring_picture
        a = (r"\foreach \j/\name in {1/top,4/middle,7/bottom}"
             r"\draw[->] (0,0) -- (0,1) node[left] {up};"
             r"\draw[->] (0,1) -- (1,1) node[right] {down};")
        b = a.replace("1/top,4/middle,7/bottom", "1/顶层,4/中层,7/底层")
        b = b.replace("{up}", "{上行}").replace("{down}", "{下行}")

        def geometry(s):
            return features(r"\begin{tikzpicture}" + s + r"\end{tikzpicture}")["tikz_geometry"]

        x, y = superstring_picture(a, b)
        self.assertEqual(geometry(x), geometry(y))
        for old, new in (("4/中层", "5/中层"), ("下行", "上行")):
            with self.assertRaises(ValueError):
                superstring_picture(a, b.replace(old, new))
        swapped = b.replace("上行", "临时").replace("下行", "上行").replace("临时", "下行")
        for bad in (swapped, b.replace("->", "<-"), b.replace("(1,1)", "(2,1)")):
            x, y = superstring_picture(a, bad)
            self.assertNotEqual(geometry(x), geometry(y))

    def test_superstring_placement(self):
        from structure import superstring_annotations
        a = r"\text{blocked occurrences of }s\text{ in }T"
        b = r"\text{词 }s\text{ 在 }T\text{ 中受阻的出现}"
        self.assertEqual(superstring_annotations(a, b), a)
        for old, new in (("}s", "}t"), ("}T", "}U"), ("受阻", "未受阻")):
            with self.assertRaises(ValueError):
                superstring_annotations(a, b.replace(old, new))

    def test_grading_conditions(self):
        from structure import grading_annotations
        en = r"\[P=0\text{if }r+s<n-d,\quad Q=0\text{whenever }|r-s|>1\]"
        zh = en.replace("if ", "若 ").replace("whenever ", "只要 ")
        self.assertEqual(grading_annotations(en, zh), en)
        with self.assertRaises(ValueError):
            grading_annotations(en, zh.replace("若", "只要"))
        for before, after in (("<", ">"), ("n-d", "n+d"), ("|r-s|", "|r+s|")):
            changed = grading_annotations(en, zh.replace(before, after))
            self.assertNotEqual(features(en)["display"], features(changed)["display"])

    def test_grading_journal_and_preprint(self):
        from structure import grading_titles
        en = r"\bibitem{Kane2011}\emph{degree-$d$ threshold functions}\emph{degree-$d$ polynomials}"
        journal = en + "\n译名《$d$ 次多项式阈值函数的高斯表面积与噪声敏感度》。"
        second = "预印本题名为《$d$ 次多项式的高斯表面积与噪声敏感度》。"
        self.assertEqual(grading_titles(en, journal + second), journal)
        for changed in (journal, journal + second.replace("$d$", "$k$"),
                        journal.replace("阈值函数", "") + second):
            with self.assertRaises(ValueError):
                grading_titles(en, changed)

    def test_labels_and_index_sets(self):
        from structure import recovery_annotations as align
        a = r"\sum_{j\text{ active}}a_j+\sum_{j\text{ inactive}}b_j"
        b = r"\sum_{j\text{ 为活跃客户}}a_j+\sum_{j\text{ 为非活跃客户}}b_j"
        self.assertEqual(align(a, b), a)
        with self.assertRaises(ValueError):
            align(a, b.replace("非活跃", "活跃"))
        a = r"\sum_{i\text{ bad and }\lambda\le TP_i}d_i"
        b = r"\sum_{i\text{ 为坏中心且 }\lambda\le TP_i}d_i"
        self.assertEqual(align(a, b), a)
        with self.assertRaises(ValueError):
            align(a, b.replace("且", "或"))

    def test_clause_predicates_and_indices(self):
        from structure import recovery_annotations as align
        a = r"j\text{ is removed in the same atomic step as }p"
        b = r"j\text{ 与 }p\text{ 在同一原子步骤中被移除}"
        self.assertEqual(align(a, b), a)
        for key, value in (("同一", "不同"), ("p", "q"), ("j", "i")):
            with self.assertRaises(ValueError):
                align(a, b.replace(key, value))
        a = r"j\in R\text{, rank }q\text{ in }R"
        b = r"j\in R\text{，在 }R\text{ 中排名为 }q"
        self.assertEqual(align(a, b), a)
        with self.assertRaises(ValueError):
            align(a, b.replace("}R", "}P"))

    def test_probability_qualification(self):
        from structure import recovery_annotations as align
        a = r"\text{with probability at least }1-\zeta"
        b = r"\text{成立的概率至少为 }1-\zeta"
        self.assertEqual(align(a, b), a)
        with self.assertRaises(ValueError):
            align(a, b.replace("至少", "至多"))


class MatchingChecks(unittest.TestCase):
    def test_parity_cut_and_low_degree(self):
        from structure import matching_annotations as align
        a = r"\text{if \(g\) has block degree at most \(D\)}\quad E(p)\text{ is a cut}"
        b = r"\text{若 \(g\) 的块次数至多为 \(D\)}\quad E(p)\text{ 是一个割}"
        self.assertEqual(align(a, b), a)
        for key, value in (("至多", "至少"), ("是一个", "不是一个"), ("D", "2D")):
            with self.assertRaises(ValueError):
                align(a, b.replace(key, value))

    def test_table_condition(self):
        from structure import matching_annotations as align
        a = r"M\text{ has table }t\text{ at }Z"
        b = r"M\text{ 的计数表为 }t\text{，所用划分为 }Z"
        self.assertEqual(align(a, b), a)
        with self.assertRaises(ValueError):
            align(a, b.replace("计数表", "划分"))


class ThresholdChecks(unittest.TestCase):
    def test_partial_marginal_and_success_event(self):
        from structure import threshold_annotations as align
        a = r"\sum_{h\text{ partial}}d(i,h)\quad\text{mass test succeeds}"
        b = r"\sum_{h\text{ 的边际概率为正且未饱和}}d(i,h)\quad\text{质量检验成功}"
        self.assertEqual(align(a, b), a)
        for phrase in ("且未饱和", "成功"):
            with self.assertRaises(ValueError):
                align(a, b.replace(phrase, ""))

    def test_raw_scalar_cells_and_repeated_header(self):
        from structure import coefficient_tables
        header = r"\toprule $i$&Endpoints and splits&$a$\\"
        table = r"\begin{longtable}" + header + r"\endfirsthead" + header + r"\endhead\bottomrule\endfoot"
        row = r" 1&$0,.2$&4\\" + "\n"
        src = "".join(table + "\n" + row*n + r"\end{longtable}" for n in (14, 21))
        zh = src.replace("Endpoints and splits", "端点与分点")
        coefficient_tables(src, zh)
        for key, value in (("端点与分点", ""), ("1&", "0&"), ("&4", "&5"),
                           (".2", "-.2"), (row, ""), ("endfirsthead", "endhead")):
            with self.assertRaises(ValueError):
                coefficient_tables(src, zh.replace(key, value, 1))


class UnitSchedulingChecks(unittest.TestCase):
    def test_drawing_options_and_caption(self):
        a = r"\draw[dashed,black!60,rounded corners=2pt] (1,2) rectangle (4,5);"
        self.assertNotIn("rounded corners", tikz_prose(a))
        self.assertIn("rounded corners", tikz_prose(a + r"\node {rounded corners};"))
        self.assertIn("time in the new frame", tikz_prose(a + r"\caption{time in the new frame}"))

    def test_boundary_time(self):
        a = r"\[ G\cap\{x:\text{\(x\) is scheduled at or before \(a\)}\}\]"
        b = r"\[ G\cap\{x:\text{\(x\) 的调度时刻不晚于 \(a\)}\}\]"
        self.assertEqual(features(a), features(b))
        for old, new in ((r"\(x\)", r"\(z\)"), (r"\(a\)", r"\(b\)"), ("不晚于", "晚于")):
            self.assertNotEqual(features(a), features(b.replace(old, new)))

    def test_pgf_dependencies(self):
        from structure import compare
        import tempfile
        from pathlib import Path
        from shutil import copytree
        src = Path(__file__).resolve().parents[1] / "paper_updates"
        zh = src / "translated/0242"
        with tempfile.TemporaryDirectory() as folder:
            en = Path(folder) / "input"
            copytree(src / "original/0242/build", en)
            self.assertTrue(compare(en, zh)["ok"])
            path = en / "tex/runtime/unexpected.tex"
            path.write_text(r"\section{Added text}", encoding="utf8")
            with self.assertRaisesRegex(ValueError, "PGF runtime"):
                compare(en, zh)
            path.unlink()
            changed = next((en / "tex/runtime").rglob("*.tex"))
            changed.write_bytes(changed.read_bytes() + b"\n% edited\n")
            with self.assertRaisesRegex(ValueError, "PGF runtime"):
                compare(en, zh)


class TraceLowerBoundChecks(unittest.TestCase):
    def test_displacement_range(self):
        a = r"\[|Y_I|\le T_j/8\text{ for every level-$j$ vertex }I,\ 1\le j<b\]"
        b = a.replace(" for every level-$j$ vertex ", " 对第 $j$ 层的每个顶点 ")
        self.assertEqual(features(a), features(b))
        for old, new in (("8", "6"), ("$j$", "$h$"), ("j<b", r"j\le b")):
            self.assertNotEqual(features(a), features(b.replace(old, new)))

    def test_shared_shift_on_path(self):
        a = r"""\begin{tikzpicture}
        \draw[->] (1,2)--(4,5) node[below] {middle-half plateau: $V_I=V_G$};
        \end{tikzpicture}"""
        b = a.replace("middle-half plateau: ", "中间一半的平台上 ")
        self.assertEqual(features(a), features(b))
        for old, new in (("V_G", "H_G"), ("4,5", "4,2"), ("->", "<-")):
            self.assertNotEqual(features(a), features(b.replace(old, new)))


class HellingerChecks(unittest.TestCase):
    def test_case_logic(self):
        en = r"\[Y_0>0\quad\hbox{or}\quad (Y_1>0\ \hbox{and}\ Y_2>0).\]"
        zh = en.replace("{or}", "{或}").replace("{and}", "{且}")
        self.assertEqual(features(en), features(zh))
        self.assertNotEqual(features(en), features(zh.replace("或", "且")))
        self.assertNotEqual(features(en), features(zh.replace("且", "或")))

    def test_parity(self):
        en = r"\[\sum_{\substack{1\leq j\leq k\\j\ {\rm odd}}} x^{j-1}\]"
        zh = en.replace(r"{\rm odd}", r"\text{为奇数}")
        self.assertEqual(features(en), features(zh))
        self.assertNotEqual(features(en), features(zh.replace("奇数", "偶数")))

    def test_range_and_lower_bound(self):
        en = r"\[\text{lower bound for }L(m)\qquad\text{upper bound for }R(m,s)\]"
        zh = r"\[L(m)\text{ 的下界}\qquad R(m,s)\text{ 的上界}\]"
        self.assertEqual(features(en), features(zh))
        self.assertNotEqual(features(en), features(zh.replace("下界", "上界")))

    def test_table_numbers_outside_math(self):
        from structure import guard_hellinger
        en = r"\begin{tabular}{rcr}Case 1 & 141 & $-335$\\\end{tabular}\label{ind:tab:parameters}"
        zh = en.replace("Case", "情形")
        self.assertFalse(guard_hellinger(en, zh))
        for before, after in (("141", "114"), ("141", "-141"), ("-335", "335"), ("1 &", "2 &")):
            self.assertTrue(guard_hellinger(en, zh.replace(before, after)))


class HittingListChecks(unittest.TestCase):
    def test_word_predicate_keeps_alphabet_and_length(self):
        a = r"\[\{h_w:w\text{ is a word on }[n],\ |w|\leq D\}\]"
        b = r"\[\{h_w:w\text{ 是字母表 }[n]\text{ 上的字},\ |w|\leq D\}\]"
        self.assertEqual(features(a), features(b))
        for before, after in (("[n]", "[m]"), (r"\leq", r"\geq"), ("h_w", "h_v")):
            self.assertNotEqual(features(a), features(b.replace(before, after)))

    def test_arrow_and_axis_keep_formula_and_direction(self):
        a = r"""\begin{tikzpicture}
        \draw[->] (bounds) -- node[above] {explicit rational entries; $d\le2ns^2$} (tuple);
        \draw[->] (-.2,-2)--(6.6,-2) node[right] {order in $z-i$};
        \end{tikzpicture}"""
        b = a.replace("explicit rational entries; ", "显式有理数矩阵元，").replace(
            "order in $z-i$", "关于 $z-i$ 的阶")
        self.assertEqual(features(a), features(b))
        for before, after in ((r"\le", r"\ge"), ("z-i", "z+i"), ("->", "<-")):
            self.assertNotEqual(features(a), features(b.replace(before, after)))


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


class ReferenceAndBoundChecks(unittest.TestCase):
    def test_translated_reference_in_preamble(self):
        a = r"\newcommand{\BScaling}{Theorem~1.2 of~\cite{RuledApproximation2026}}"
        b = r"\newcommand{\BScaling}{文献\cite{RuledApproximation2026}的定理~1.2}"
        self.assertEqual(preamble(a), preamble(b))
        for old, changed in (("1.2", "4.1"), ("定理", "推论"), ("2026", "2027")):
            self.assertNotEqual(preamble(a), preamble(b.replace(old, changed)))

    def test_retained_indices(self):
        a = r"\[\sum_{l\ \mathrm{retained}} |T_l|\]"
        b = r"\[\sum_{l\ \text{被保留}} |T_l|\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("T_l", "T_j")))

    def test_feedback_article_and_variables(self):
        a = r"\[F\text{ is a feedback vertex set of }G\]"
        b = r"\[F\text{ 是反馈顶点集，所在图为 }G\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("}G", "}H")))
        self.assertNotEqual(features(a), features(a.replace(" a ", " $a$ ")))

    def test_prover_label(self):
        a = r"\[\text{$U$-prover:}\quad x\]"
        b = r"\[\text{$U$ 证明者}\quad x\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("$U$", "$O$")))

    def test_friedgut_date_and_locator(self):
        a = r"\cite[Theorem~1.1 in the February 3, 1998 author manuscript]{Friedgut1998}"
        b = r"\cite[作者手稿（1998 年 2 月 3 日）中的定理~1.1]{Friedgut1998}"
        self.assertEqual(features(a), features(b))
        for bad in (b.replace("3 日", "4 日"), b.replace("1.1", "4.1")):
            self.assertNotEqual(features(a), features(bad))

    def test_shared_row_in_figure(self):
        a = r"\begin{tikzpicture}\draw (a) -- node[above] {shared row $r_0$} (b);\end{tikzpicture}"
        b = a.replace("shared row", "共享行")
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("r_0", "r_1")))

    def test_bound_location(self):
        self.assertTrue(doubled_comparison(r"超过 \(>4\zeta\)"))
        self.assertFalse(doubled_comparison(r"超过 \(\ell+\zeta\)，增益下界 \(>4\zeta\)"))

    def test_named_tikz_node(self):
        a = r"\begin{tikzpicture}\node[box] (v) {rate \(k>0\)};\end{tikzpicture}"
        b = a.replace("rate", "速率")
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("(v)", "(w)")))
        self.assertNotEqual(features(a), features(b.replace(">", "<")))


class DepthChecks(unittest.TestCase):
    def test_occupied_depth_variable(self):
        a = r"\[ \#\{Q\text{ occupied depth-}p\text{ cells}\} \]"
        b = r"\[ \#\{Q\text{ 为被占用的深度 }p\text{ 单元}\} \]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("}p", "}q")))

    def test_tikz_axis(self):
        a = r"\begin{tikzpicture}\draw (0,0)--(1,0) node[right] {depth$/b$};\end{tikzpicture}"
        b = a.replace("depth", "深度")
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("/b", "/c")))
        self.assertNotEqual(features(a), features(b.replace("1,0", "2,0")))


class LineBreakChecks(unittest.TestCase):
    def test_inline_formula_immediately_after_break(self):
        src = r"$j,r$ increase\\$m$ decreases"
        self.assertEqual(len(features(src)["inline"]), 2)
        self.assertNotEqual(features(src), features(src.replace("$m$", "$n$")))

    def test_tikz_inline_math_after_break(self):
        a = r"\begin{tikzpicture}\node (time) {\(s\)\\\(\gamma_\sigma<\gamma\)};\end{tikzpicture}"
        self.assertEqual(len(features(a)["nodes"][0]), 2)
        self.assertNotEqual(features(a), features(a.replace("<",">")))

    def test_extremal_gap(self):
        src = r"\[\text{a fixed improvement below the time exponent \(s\) at one transition}\]"
        zh = r"\[\text{一次过渡中比时间指数 \(s\) 有固定改进}\]"
        self.assertEqual(features(src), features(zh))
        self.assertNotEqual(features(src), features(zh.replace("(s", "(t")))

    def test_vertical_spacing_is_not_display_math(self):
        self.assertEqual(len(features(r"abc\\[3pt]$x$")["inline"]), 1)
        with self.assertRaises(ValueError):
            features(r"\[x")

    def test_named_node_with_position(self):
        a = r"\begin{tikzpicture}\node[block] (B) at (1,2) {test $x$};\end{tikzpicture}"
        self.assertEqual(features(a), features(a.replace("test", "检验")))
        self.assertNotEqual(features(a), features(a.replace("(1,2)", "(2,1)")))


class CompanionChecks(unittest.TestCase):
    def test_companion_label(self):
        a = r"\CompanionRef{uniformization}{thm:retained-tests}"
        self.assertNotEqual(features(a), features(a.replace("thm:", "cor:")))

    def test_collar_preserves_radius(self):
        a = r"\[0\text{ on a fixed collar of }\partial D_{D_0}\]"
        b = r"\[0\text{ 在 }\partial D_{D_0}\text{ 的一个固定领形邻域上}\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("D_0", "D_1")))

    def test_prose_inside_wave_estimates(self):
        for en, zh in [
            (r"\[u\text{ belongs to its label's list}\]", r"\[u\text{ 属于其标签的列表}\]"),
            (r"\[\sum_{Q\text{ a }K^2\text{-cube}}u\]", r"\[\sum_{Q\text{ 为 }K^2\text{-立方体}}u\]"),
            (r"\[u\text{ good off-wall in the same cell}\]", r"\[u\text{ 为同一单元内的良好墙外端点}\]"),
        ]:
            self.assertEqual(features(en), features(zh))
            self.assertNotEqual(features(en), features(zh.replace("u", "v")))
        self.assertNotEqual(features(r"$a+b$"), features(r"$b$"))

    def test_selector_arrow_keeps_index_and_target(self):
        a = r"\begin{tikzpicture}\draw (u)--node[above left,align=right] {$y_n(t)$: selector $i$ succeeds\\earlier children rejected}(childi);\end{tikzpicture}"
        b = a.replace(": selector ", "：选择函数 ").replace(r" succeeds\\earlier children rejected", r" 成功\\排除先前的子节点")
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("$i$", "$j$")))
        self.assertNotEqual(features(a), features(b.replace("(childi)", "(childm)")))

    def test_disk_and_column_annotations(self):
        for en, zh in (
            (r"$F_{1m}=\max_{[i,j]\text{ a run}}F_{ij}$", r"$F_{1m}=\max_{[i,j]\text{ 为游程}}F_{ij}$"),
            (r"$F=0\text{a.e.}$", r"$F=0\text{几乎处处。}$"),
            (r"$\sum_{G\ \mathrm{current}}F$", r"$\sum_{G\ \text{为当前组}}F$"),
            (r"$\sum_{m\ \mathrm{core\ in}\ \mathcal D}F$", r"$\sum_{m\ \text{为核心且属于}\ \mathcal D}F$"),
        ):
            self.assertEqual(features(en), features(zh))
            self.assertNotEqual(features(en), features(zh.replace("F", "E")))
        self.assertNotEqual(features(r"$F=0\text{a.e.}$"), features(r"$F=0$"))

    def test_portal_and_position_preserve_variables(self):
        a = r"\[F(v)\text{if $v$ is in the layer of $\nu$ or is a child portal}\]"
        b = r"\[F(v)\text{若 $v$ 在 $\nu$ 的层中或为子节点的通道点}\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace(r"\nu", r"\mu")))
        a = r"\begin{tikzpicture}\fill (0,0) circle (.035) node[below left] {$0$};\end{tikzpicture}"
        b = a.replace("below left", "below right")
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace(".035", ".35")))

    def test_pseudocode_edits_require_new_review(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from shutil import copytree
        from structure import compare
        base = Path(__file__).resolve().parents[1] / "paper_updates"
        with TemporaryDirectory() as tmp:
            z = Path(tmp) / "zh"
            copytree(base / "translated/0180", z)
            f = z / "sections/09-conditional-floor-verification.tex"
            src = f.read_text(encoding="utf-8")
            self.assertIn("for r=0..8:", src)
            f.write_text(src.replace("for r=0..8:", "for r=0..7:"), encoding="utf-8")
            report = compare(base / "original/0180/build", z)
            self.assertTrue(any("unreviewed pseudocode or caption change" in e
                                for e in report["errors"]))

    def test_ae_is_required(self):
        a = r"\[f=0\text{a.e. on }G\]"
        b = r"\[f=0\text{几乎处处成立于 }G\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("几乎处处", "")))


class GameAnnotations(unittest.TestCase):
    def test_witness_and_index_sign(self):
        en = r"\[b(S)>3/4\text{if $z$ has a claim outside $I_-$}\]"
        zh = r"\[b(S)>3/4\text{若 $z$ 在 $I_-$ 之外有申领}\]"
        self.assertEqual(features(en), features(zh))
        for x, y in [("$z$", "$y$"), ("I_-", "I_+"), (">", "<"), ("3/4", "4/3")]:
            self.assertNotEqual(features(en), features(zh.replace(x, y)))

    def test_dominion_and_hyphen(self):
        en = r"\[D\text{ is a $J$-dominion in $H$ and }|D|\le b_J\]"
        zh = r"\[D\text{ 是一个 $J$-支配域，位于 $H$ 中，且 }|D|\le b_J\]"
        self.assertEqual(features(en), features(zh))
        self.assertNotEqual(features(en), features(zh.replace("$J$", "$Q$")))
        en = r"\[(v,c)\text{ is energy-winning in }G \iff c-a>0\]"
        zh = r"\[(v,c)\text{ 在 }G\text{ 的能量博弈中获胜} \iff c-a>0\]"
        self.assertEqual(features(en), features(zh))
        self.assertNotEqual(features(en), features(zh.replace("c-a", "c+a")))


class ManuscriptTitleChecks(unittest.TestCase):
    def test_nested_and_multiline(self):
        title = r"\texorpdfstring{$n\log n$}{n log n}" + "\n阶的单格覆盖界"
        src = "\\title[short]{" + title + "}\n" + r"\author{作者}"
        self.assertEqual(manuscript_title(src), title)
        self.assertNotEqual(features(title), features(manuscript_title(src.replace("log n$", "log m$"))))
        self.assertEqual(manuscript_title(src.replace("界}", "界")), "")

    def test_escaped_braces(self):
        title = r"集合 $\{x\}$ 与符号 $\}$"
        self.assertEqual(manuscript_title(r"\title{" + title + "}"), title)

    def test_hankel(self):
        a = r"\[Y\text{ a Hankel matrix on }H\]"
        b = r"\[Y\text{ 为 Hankel 矩阵，作用于 }H\]"
        self.assertEqual(features(a), features(b))
        self.assertNotEqual(features(a), features(b.replace("}H", "}K")))


class DrawingAndBibliography(unittest.TestCase):
    def test_split_report(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from shutil import copytree
        from structure import compare
        from check import merge_indexes

        base = Path(__file__).resolve().parents[1] / "paper_updates"
        with TemporaryDirectory() as tmp:
            en = copytree(base / "original/0240/build", Path(tmp) / "en")
            zh = copytree(base / "translated/0240", Path(tmp) / "zh")
            self.assertEqual(compare(en, zh)["errors"], [])
            for file, old, new in (
                    ("summary.tex", "n^", "m^"),
                    ("main.tex", "s-part-1", "s-other"),
                    ("part-1.tex", "（2）", "（3）"),
                    ("part-1.tex", r"\hypertarget{eq-8}", r"\hypertarget{eq-7}")):
                p = zh / file
                text = p.read_text(encoding="utf-8")
                self.assertIn(old, text)
                p.write_text(text.replace(old, new, 1), encoding="utf-8")
                self.assertFalse(compare(en, zh)["ok"])
                p.write_text(text, encoding="utf-8")
            main = en / "main.tex"
            main.write_bytes(main.read_bytes().replace(b"pages=-", b"pages=1"))
            with self.assertRaisesRegex(ValueError, "Unexpected two-PDF driver"):
                compare(en, zh)
        self.assertEqual(merge_indexes(({"a": ""}, {}), ({}, {"k": "2"})), ({"a": ""}, {"k": "2"}))
        with self.assertRaisesRegex(ValueError, "Duplicate key"):
            merge_indexes(({"a": ""}, {}), ({"a": ""}, {}))

    def test_sibling_bibliography(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from structure import compare

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            en, zh, refs = root / "manuscript", root / "zh", root / "references"
            for directory in (en, zh, refs):
                directory.mkdir()
            original = r"""\documentclass{article}
\title{Trace}
\author{OpenAI}
\date{October 5, 2026}
\begin{document}
\maketitle
\cite{a}
\input{../references/references}
\end{document}
"""
            target = original.replace("Trace", "迹").replace("October 5, 2026", "2026年10月5日")
            target = target.replace("../references/references", "references")
            (en / "main.tex").write_text(original, encoding="utf-8")
            (zh / "main.tex").write_text(target, encoding="utf-8")
            item = "\\begin{thebibliography}{9}\n\n\\bibitem{a} A. A $k$-mer.\n\n\\end{thebibliography}"
            (refs / "references.tex").write_text(item, encoding="utf-8")
            translated = item.replace("mer.", "mer.\n译名《一个 $k$ 元子串》。")

            def check(text):
                (zh / "references.tex").write_text(text, encoding="utf-8")
                return compare(en, zh)

            self.assertEqual(check(translated)["errors"], [])
            for malformed in (item, translated.replace("A.", "B."), translated.replace("个 $k$", "个 $j$")):
                self.assertFalse(check(malformed)["ok"])
            (zh / "main.tex").write_text(target.replace("{references}", "{other}"), encoding="utf-8")
            self.assertFalse(check(translated)["ok"])
            (en / "main.tex").write_text(original.replace(r"\cite{a}", r"\input{../references/references}"),
                                         encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Ambiguous sibling"):
                check(translated)

    def test_no_blank_lines(self):
        src = "\\begin{thebibliography}{9}\n\\bibitem{a} A\n\\bibitem{b} B\n\\end{thebibliography}"
        parts = paragraphs(src)
        self.assertEqual(len(parts), 2)
        self.assertEqual("\n".join(parts), src)
        self.assertTrue(parts[1].startswith(r"\bibitem{b}"))

    def test_arc_and_anchor_keys_only(self):
        src = r"\draw[black,line width=1pt] (0,0) arc[start angle=0,end angle=35,radius=1];"
        src += r"\node[anchor=north west] {north west};"
        self.assertIn("{north west}", tikz_prose(src))
        self.assertNotIn("end angle", tikz_prose(src))
        self.assertNotIn("anchor=north west", tikz_prose(src))
        a = r"\begin{tikzpicture}" + src + r"\end{tikzpicture}"
        self.assertNotEqual(features(a), features(a.replace("35", "36")))


    def test_labelled_distribution_and_tag_predicates(self):
        for original, translated, replacement in (
                (r"i\text{ is not a dictator}", r"i\text{ 不是独裁型问题}", r"j\text{ 不是独裁型问题}"),
                (r"(i,j)\text{ is not a tag of sign }s", r"(i,j)\text{ 不是符号为 }s\text{ 的标记型问题}",
                 r"(i,j)\text{ 不是符号为 }t\text{ 的标记型问题}"),
                (r"\theta\ \mathrm{uniform\ on}\ T", r"\theta\ \text{均匀取自}\ T", r"\theta\ \text{均匀取自}\ U"),
                (r"d\text{ is a negative-type semimetric}", r"d\text{ 为负型半度量}", r"e\text{ 为负型半度量}")):
            def display(content):
                return features(r"\[" + content + r"\]")["display"]
            self.assertEqual(display(original), display(translated))
            self.assertNotEqual(display(original), display(replacement))

    def test_conditional_kernel_arrow(self):
        fig = (r"\begin{tikzpicture}\draw[map] (ordinary.south) -- node[right,font=\scriptsize] "
               r"{amplitude response} (amplitude.north);\end{tikzpicture}")
        zh = fig.replace("amplitude response", "振幅响应")
        self.assertEqual(features(fig)["tikz_geometry"], features(zh)["tikz_geometry"])
        bad = zh.replace("amplitude.north", "width.north")
        self.assertNotEqual(features(fig)["tikz_geometry"], features(bad)["tikz_geometry"])


    def test_bin_tree_path(self):
        en = r"\[q_\pi\ge d\quad\text{for every root-to-leaf path $\pi$ in $T^\sigma$}\]"
        zh = r"\[q_\pi\ge d\quad\text{对每条从根到叶的路径 $\pi$（在 $T^\sigma$ 中）}\]"
        self.assertEqual(features(en)["display"], features(zh)["display"])
        for before, after in ((r"\sigma", r"\tau"), (r"\ge", r"\le"), (r"$\pi$", r"$\phi$")):
            self.assertNotEqual(features(en)["display"], features(zh.replace(before, after))["display"])

    def test_bin_edge_predicate(self):
        en = r"\[v\text{ is an endpoint of }e\]"
        zh = r"\[v\text{ 是 }e\text{ 的一个端点}\]"
        self.assertEqual(features(en)["display"], features(zh)["display"])
        self.assertNotEqual(features(en)["display"], features(zh.replace("}e", "}f"))["display"])


    def test_matching_bound(self):
        en = r"\[s_d\le5C\quad\text{for every bin with a \(U\)-contact}\]"
        zh = r"\[s_d\le5C\quad\text{对每个与 \(U\) 相接的箱}\]"
        self.assertEqual(features(en)["display"], features(zh)["display"])
        for old, new in (("U", "V"), ("5C", "4C"), (r"\le", r"\ge")):
            self.assertNotEqual(features(en)["display"], features(zh.replace(old, new))["display"])

    def test_matching_edge_copy(self):
        en = r"\[\sum_{c\text{ a current copy of }e} h_c\]"
        zh = r"\[\sum_{c\text{ 是边 }e\text{ 的当前副本}} h_c\]"
        self.assertEqual(features(en)["display"], features(zh)["display"])
        for old, new in (("}e", "}f"), ("h_c", "h_e")):
            self.assertNotEqual(features(en)["display"], features(zh.replace(old, new))["display"])

    def test_missing_loop_quantifier_and_sign(self):
        from structure import missing_predicate
        en = (r"xU_e^\sigma(z)x\text{ fails for }x\in C," + "\n"
              + r"       \text{ where }C\subseteq D^\sigma")
        zh = (r"xU_e^\sigma(z)x\text{ 对所有 }x\in C\text{ 均不成立}," + "\n"
              + r"       \text{ 其中 }C\subseteq D^\sigma")
        self.assertEqual(missing_predicate(en, zh), en)
        for a, b in (("所有", "某个"), ("不成立", "成立"), ("C", "B"), (r"D^\sigma", r"D^+")):
            with self.assertRaises(ValueError):
                missing_predicate(en, zh.replace(a, b))
        with self.assertRaises(ValueError):
            missing_predicate(en.replace("fails", "holds"), zh)


    def test_liveness_lanes_and_support(self):
        from structure import liveness_annotations
        en = (r"\text{left}&\text{incoming tip}&\text{outgoing tip}\\"
              r"\text{right}&\text{outgoing tip}&\text{incoming tip}")
        zh = (r"\text{左侧}&\text{入端}&\text{出端}\\"
              r"\text{右侧}&\text{出端}&\text{入端}")
        self.assertEqual(liveness_annotations(en, zh), en)
        swapped = zh.replace("入端", "?").replace("出端", "入端").replace("?", "出端")
        with self.assertRaises(ValueError):
            liveness_annotations(en, swapped)
        en = r"\text{$a$ does not pair left $i$ with right $i$}"
        zh = r"\text{$a$ 未将左侧 $i$ 与右侧 $i$ 配对}"
        self.assertEqual(liveness_annotations(en, zh), en)
        for bad in (zh.replace("未", ""), zh.replace("$i$", "$j$", 1)):
            with self.assertRaises(ValueError):
                liveness_annotations(en, bad)

    def test_liveness_slot_label_placement(self):
        from structure import liveness_picture
        en = (r"\begin{tikzpicture}\node at (0,0) {Active slot};"
              r"\node at (5,0) {Unused slot};\end{tikzpicture}")
        zh = en.replace("Active slot", "启用的槽位").replace("Unused slot", "未用的槽位")
        self.assertEqual(liveness_picture(en, zh), (zh, zh))
        with self.assertRaises(ValueError):
            liveness_picture(en, zh.replace("启用", "?").replace("未用", "启用").replace("?", "未用"))


class FourierChecks(unittest.TestCase):
    def test_gate_roles_and_costs(self):
        from structure import fourier_annotations
        en = r"\text{side}\quad\text{center}\quad\text{ gates}\quad\text{ depth}"
        zh = r"\text{侧连线}\quad\text{中心连线}\quad\text{ 个门}\quad\text{ 的深度}"
        self.assertEqual(fourier_annotations(en, zh), en)
        for bad in (zh.replace("侧连线", "中心连线"), zh.replace(" 个门", " 的深度")):
            with self.assertRaises(ValueError):
                fourier_annotations(en, bad)

    def test_gate_endpoints(self):
        from structure import fourier_annotations
        en = r"\[\mathrm{source}\to1,\mathrm{last}\to\mathrm{sink}\]"
        zh = r"\[\text{源}\to1,\text{最后一次}\to\text{汇}\]"
        self.assertEqual(fourier_annotations(en, zh), en)
        self.assertNotEqual(features(en), features(fourier_annotations(en, zh.replace("源", "汇"))))

    def test_fourier_packing(self):
        from pathlib import Path
        from structure import fourier_sectors
        path = Path(__file__).resolve().parents[1] / "paper_updates/translated/0250/figures/sectors.tikz"
        data = path.read_text(encoding="utf-8")
        fourier_sectors(data)
        for wrong in (data.replace("$4$", "$2$"), data.replace("sectorGold", "sectorGreen"),
                      data.replace("坐标对", "单点"), data.replace(r"C\otimes C", "C")):
            with self.assertRaises(ValueError):
                fourier_sectors(wrong)


class SwitchChecks(unittest.TestCase):
    def test_switch_conditions(self):
        from structure import switch_annotations
        src = r"G'\text{ a switch neighbor of }G\quad\text{disjoint}"
        zh = r"G'\text{ 交换相邻于 }G\quad\text{互不相交}"
        self.assertEqual(features(src), features(switch_annotations(src, zh)))
        with self.assertRaises(ValueError):
            switch_annotations(src, zh.replace("互不相交", "交集大小为一"))

    def test_citation_location(self):
        from structure import switch_annotations
        en = r"\cite[Theorems~2 and~7 and Appendix~A]{CK18}"
        zh = r"\cite[定理~2 和~7 及附录~A]{CK18}"
        self.assertEqual(zh, switch_annotations(en, zh))
        for bad in (zh.replace("附录~A", "附录~B"), zh.replace("定理", "引理")):
            with self.assertRaises(ValueError):
                switch_annotations(en, bad)

    def test_augmented_matrix(self):
        from structure import switch_annotations
        en = r"\begin{tabular}{ll}A path & $s_i-1$ (sum $1$)\end{tabular}"
        zh = r"\begin{tabular}{ll}道 & $s_i-1$（列和为 $1$）\end{tabular}"
        self.assertEqual(zh, switch_annotations(en, zh))
        for wrong in (zh.replace("道", "单条边"), zh.replace("$1$", "$2$")):
            with self.assertRaises(ValueError):
                switch_annotations(en, wrong)


class SensitivityChecks(unittest.TestCase):
    def test_predicate_conditions(self):
        from structure import sensitivity_annotations
        a = r"\text{for every edge }i\to j\text{ within }I"
        b = r"\text{对每条边 }i\to j\text{，其中两端点均在 }I"
        sensitivity_annotations(a, b)
        with self.assertRaises(ValueError):
            sensitivity_annotations(a, b.replace("每条边", "某条边"))

    def test_gate_not_target(self):
        from structure import sensitivity_annotations
        a = r"\begin{tikzpicture}\node {One gate condition\\per outgoing neighbour \(j\)};\end{tikzpicture}"
        b = r"\begin{tikzpicture}\node {每个出邻点 \(j\)\\对应一个门控条件};\end{tikzpicture}"
        sensitivity_annotations(a, b)
        for wrong in (b.replace("门控", "目标"), b.replace("出邻点", "入邻点")):
            with self.assertRaises(ValueError):
                sensitivity_annotations(a, wrong)

    def test_footnote_credit(self):
        from structure import sensitivity_annotations
        a = r"\footnote{Meiburg, GPT-5.6-Sol, Lean}"
        b = r"\footnote{Meiburg、GPT-5.6-Sol 和 Lean}"
        sensitivity_annotations(a, b)
        with self.assertRaises(ValueError):
            sensitivity_annotations(a, b.replace("5.6", "6.5"))


class ParityLiftChecks(unittest.TestCase):
    def test_unrestricted_incidence(self):
        from structure import parity_helper
        a = r"\draw (helper) -- node[test,sloped,above] {unrestricted} (right);"
        b = a.replace("unrestricted", "无限制")
        self.assertEqual(parity_helper(a, b), a)
        for wrong in (b.replace("无限制", "相等"), b.replace("(right)", "(left)"), ""):
            with self.assertRaises(ValueError):
                parity_helper(a, wrong)

    def test_parity_conditions(self):
        from structure import parity_annotations
        a = (r"\text{joint refinement}\text{separate refinement}"
             r"\text{the choice system has no successful choice}"
             r"\text{for every main type \(\ell\) absent from \(S\).}")
        b = (r"\text{联合细化}\text{分别细化}\text{该选择系统没有成功选择}"
             r"\text{对每个主类型 \(\ell\)，只要它未在 \(S\) 中出现。}")
        parity_annotations(a, b)
        for wrong in (b.replace("联合", "分别"), b.replace("没有", "有"), b.replace("未在", "在")):
            with self.assertRaises(ValueError):
                parity_annotations(a, wrong)

    def test_parity_locators(self):
        from structure import parity_annotations
        a = r"\citep[Corollary~1, p.~523]{IPZ2001}"
        b = r"\citep[推论~1，第~523 页]{IPZ2001}"
        parity_annotations(a, b)
        for wrong in (b.replace("523", "522"), b.replace("IPZ", "IP"), ""):
            with self.assertRaises(ValueError):
                parity_annotations(a, wrong)


class IdentificationChecks(unittest.TestCase):
    def test_wire_segment(self):
        from structure import identification_annotations
        a = r"\ell\text{ is not the last link of }e"
        b = r"\ell\text{ 不是导线 }e\text{ 的末段}"
        identification_annotations(a, b)
        for wrong in (b.replace("不", ""), b.replace("末段", "首段"), b.replace("}e", "}u")):
            with self.assertRaises(ValueError):
                identification_annotations(a, wrong)

    def test_twist(self):
        from structure import identification_annotations, math_tokens
        a = r"\beta_B=\delta_i b_\ell\qquad\text{when $B$ is a square in row $i$ on link $\ell$.}"
        b = r"\beta_B=\delta_i b_\ell\qquad\text{当 $B$ 是第 $i$ 行连接段 $\ell$ 上的方块时。}"
        identification_annotations(a, b)
        self.assertEqual(math_tokens(a), math_tokens(b))
        self.assertNotEqual(math_tokens(a), math_tokens(b.replace("b_", "a_")))
        with self.assertRaises(ValueError):
            identification_annotations(a, b.replace("$i$", "$j$"))

    def test_ring_diagram(self):
        from structure import identification_annotations
        a = (r"\begin{tikzpicture}\draw (v2)--node[right,text=black]{deleted}(v3);"
             r"\end{tikzpicture}")
        b = a.replace("deleted", "已删")
        self.assertEqual(identification_annotations(a, b), a)
        for wrong in (b.replace("已删", "保留"), b.replace("(v3)", "(v1)"), a):
            with self.assertRaises(ValueError):
                identification_annotations(a, wrong)

    def test_circuit_source(self):
        from structure import identification_annotations
        a = r"\cite[Proposition~3.2]{VariableWL}"
        b = r"\cite[命题~3.2]{VariableWL}"
        identification_annotations(a, b)
        with self.assertRaises(ValueError):
            identification_annotations(a, b.replace("3.2", "2.3"))


class TimeBoundChecks(unittest.TestCase):
    def test_diagonal_cutoff(self):
        from structure import wl_time_annotations
        a = r"D_b\text{ does not accept the full word }w\text{ within }t\text{ steps}."
        b = r"D_b\text{ 对完整输入字 }w\text{ 未能在 }t\text{ 步内接受}."
        wl_time_annotations(a, b)
        for wrong in (b.replace("未能", "能"), b.replace("完整", ""), b.replace("接受", "拒绝")):
            with self.assertRaises(ValueError):
                wl_time_annotations(a, wrong)

    def test_input_ports(self):
        from structure import wl_time_annotations
        a = r"\text{port 1 of }A \text{port 2 of }B"
        b = r"\text{端口 1，所属的门为 }A \text{端口 2，所属的门为 }B"
        wl_time_annotations(a, b)
        with self.assertRaises(ValueError):
            wl_time_annotations(a, b.translate(str.maketrans("12", "21")))

    def test_seam_row(self):
        from structure import wl_time_annotations
        a = r"\begin{tikzpicture}\node at (8,-1) {row $4$ (seam)};\end{tikzpicture}"
        b = a.replace("row $4$ (seam)", "第 $4$ 行（接缝）")
        wl_time_annotations(a, b)
        for wrong in (b.replace("$4$", "$3$"), b.replace("(8,-1)", "(8,1)"), a):
            with self.assertRaises(ValueError):
                wl_time_annotations(a, wrong)

    def test_game_source(self):
        from structure import wl_time_annotations
        a = r"\cite[arXiv v2, Lemma~7]{WLDimension}"
        b = r"\cite[arXiv 第 2 版，引理~7]{WLDimension}"
        wl_time_annotations(a, b)
        for wrong in (b.replace(" 2 ", " 1 "), b.replace("7", "1"), b.replace("WLDimension", "WL")):
            with self.assertRaises(ValueError):
                wl_time_annotations(a, wrong)


class VariableWLChecks(unittest.TestCase):
    def test_terminal_polarity(self):
        from structure import variable_wl_annotations
        a = r"M\text{ does not accept }w\text{the circuit has no true terminal test}\text{the scalar-image instance is consistent}"
        b = r"M\text{ 不接受 }w\text{电路没有取值为真的末端检验门}\text{标量像实例一致}"
        variable_wl_annotations(a, b)
        for wrong in (b.replace("不接受", "接受"), b.replace("没有", "有"), b.replace("一致", "不一致")):
            with self.assertRaises(ValueError):
                variable_wl_annotations(a, wrong)

    def test_response_slots(self):
        from structure import variable_wl_annotations
        a = r"\text{Duplicator wins on \(W^0,W^1\) with \(K\) slots}"
        b = r"\text{复制者在 \(W^0,W^1\) 上用 \(K\) 个槽获胜}"
        variable_wl_annotations(a, b)
        for wrong in (b.replace("复制者", "破坏者"), b.replace("K", "K-1"), b.replace("W^1", "W^0")):
            with self.assertRaises(ValueError):
                variable_wl_annotations(a, wrong)

    def test_connector_label_and_path(self):
        from structure import variable_wl_annotations
        a = r"\begin{tikzpicture}\node at (0,-2) {private color path};\end{tikzpicture}"
        b = a.replace("private color path", "专属颜色路径")
        variable_wl_annotations(a, b)
        for wrong in (b.replace("-2", "2"), b.replace("专属", "共享"), a):
            with self.assertRaises(ValueError):
                variable_wl_annotations(a, wrong)

    def test_variable_dimension_locator(self):
        from structure import variable_wl_annotations
        a = r"\citep[Section~2.2 and Theorem~1]{KieferNeuen2019}"
        b = r"\citep[第~2.2 节和定理~1]{KieferNeuen2019}"
        variable_wl_annotations(a, b)
        for wrong in (b.replace("~1", "~2"), b.replace("定理", "引理"), b.replace("2019", "2020")):
            with self.assertRaises(ValueError):
                variable_wl_annotations(a, wrong)


class MonoidHeightChecks(unittest.TestCase):
    def test_obstruction_branches(self):
        from structure import monoid_height_annotations
        a = " 0 & \\(q-t\\in W_1\\), or \\(\\mathcal A(t)\\) and no main trial is perfectly\n predicted at these boundaries;"
        b = r" 0 & \(q-t\in W_1\)，或者 \(\mathcal A(t)\) 成立且在这些边界上没有任何主试验得到完美预测。"
        monoid_height_annotations(a, b)
        for wrong in (b.replace("或者", "并且"), b.replace("没有任何", "某个"), b.replace("W_1", "W_2")):
            with self.assertRaises(ValueError):
                monoid_height_annotations(a, wrong)

    def test_stage_order_and_height(self):
        from structure import monoid_height_annotations
        a = r"\[\text{stage 4: secondary, primary}&2,\ 3\]"
        b = r"\[\text{第 4 阶段，先次级切分、后初级切分}&2,\ 3\]"
        monoid_height_annotations(a, b)
        for wrong in (b.replace("先次级", "先初级"), b.replace("4", "3"), b.replace("2,", "1,")):
            with self.assertRaises(ValueError):
                monoid_height_annotations(a, wrong)

    def test_first_mismatch(self):
        from structure import monoid_height_annotations
        a = r"\begin{tikzpicture}\node[below] at (11.1,-1.55) {first mismatch};\end{tikzpicture}"
        b = a.replace("first mismatch", "首次失配")
        monoid_height_annotations(a, b)
        for wrong in (b.replace("-1.55", "1.55"), b.replace("首次", "最后一次"), a):
            with self.assertRaises(ValueError):
                monoid_height_annotations(a, wrong)

    def test_height_locator(self):
        from structure import monoid_height_annotations
        a = r"\cite[\S3, Lemmas~3.2--3.4]{ref}"
        b = r"\cite[第~3 节，引理~3.2--3.4]{ref}"
        monoid_height_annotations(a, b)
        for wrong in (b.replace("~3 ", "~4 "), b.replace("引理", "定理"), b.replace("ref", "other")):
            with self.assertRaises(ValueError):
                monoid_height_annotations(a, wrong)


class HeightFourChecks(unittest.TestCase):
    def test_no_scale(self):
        from structure import height_four_annotations
        a = r"\[q-t\pmod n\in W\quad\text{or no scale is usable at }t.\]"
        b = r"\[q-t\pmod n\in W\quad\text{或在 }t\text{ 处没有可用尺度}.\]"
        height_four_annotations(a, b)
        for wrong in (b.replace("没有", "有"), b.replace("或", "且"), b.replace("q-t", "q+t")):
            with self.assertRaises(ValueError):
                height_four_annotations(a, wrong)

    def test_decoder_exists(self):
        from structure import height_four_annotations
        a = r"\[\text{there exists }\gamma\in\Delta_0\text{ with }A_1(t+p-p'+\gamma).\]"
        b = r"\[\text{存在 }\gamma\in\Delta_0\text{ 使得 }A_1(t+p-p'+\gamma).\]"
        height_four_annotations(a, b)
        for wrong in (b.replace("存在", "任意"), b.replace("A_1", "A_0"), b.replace("-p", "+p")):
            with self.assertRaises(ValueError):
                height_four_annotations(a, wrong)

    def test_lift_figure(self):
        from structure import height_four_annotations
        a = r"\begin{tikzpicture}\node[box] (g1d0) at (8,-1.8) {$g_1$ on $D_0^*$\\height $3$};\end{tikzpicture}"
        b = a.replace(r" on $D_0^*$\\height ", r" 在 $D_0^*$ 上\\高度 ")
        height_four_annotations(a, b)
        for wrong in (b.replace("g_1", "g_0"), b.replace("-1.8", "1.8"), b.replace("$3$", "$4$")):
            with self.assertRaises(ValueError):
                height_four_annotations(a, wrong)

    def test_dependency_graph_locator(self):
        from structure import height_four_annotations
        a = r"\citep[Section~2, pp.~616--617]{ErdosLovasz1975}"
        b = r"\citep[第~2 节，第~616--617 页]{ErdosLovasz1975}"
        height_four_annotations(a, b)
        for wrong in (b.replace("citep", "cite"), b.replace("~2", "~3"), b.replace("617", "618")):
            with self.assertRaises(ValueError):
                height_four_annotations(a, wrong)


class HeightThreeChecks(unittest.TestCase):
    def test_end_markers(self):
        from structure import height_three_annotations
        a = r"\[|t-t'|\le2h\text{ and }\eta(t')\ne\bot\Longrightarrow\zeta(t)\ne\bot.\]"
        b = a.replace(" and ", " 且 ")
        height_three_annotations(a, b)
        for wrong in (b.replace("且", "或"), b.replace(r"\ne", "="), b.replace(r"\zeta", r"\eta")):
            with self.assertRaises(ValueError):
                height_three_annotations(a, wrong)

    def test_whole_stencil(self):
        from structure import height_three_annotations
        a = r""" \begin{equation}Z(t+p-p')\ \text{or}\
             A_*(t+p-p',Q_{t+p-p'}).\end{equation}"""
        b = a.replace("{or}", "{或}")
        height_three_annotations(a, b)
        for wrong in (b.replace("或", "且"), b.replace("-p", "+p"), b.replace("Q_", "q_")):
            with self.assertRaises(ValueError):
                height_three_annotations(a, wrong)

    def test_decoder_final_guard(self):
        from structure import height_three_annotations
        a = r"\begin{tikzpicture}\node at (0,-1){When the end rule succeeds at one origin};\end{tikzpicture}"
        b = a.replace("When the end rule succeeds at one origin", "终点规则在一个原点处成功时")
        height_three_annotations(a, b)
        for wrong in (b.replace("成功", "失败"), b.replace("-1", "1")):
            with self.assertRaises(ValueError):
                height_three_annotations(a, wrong)

    def test_companion_sections(self):
        from structure import height_three_annotations
        a = r"\cite[Theorem~1.1 and Sections~2--7]{HeightThirteen}"
        b = r"\cite[定理~1.1 和第~2--7 节]{HeightThirteen}"
        height_three_annotations(a, b)
        for wrong in (b.replace("cite", "citep"), b.replace("--7", "--6"), b.replace("Thirteen", "Four")):
            with self.assertRaises(ValueError):
                height_three_annotations(a, wrong)


class DepthFiveChecks(unittest.TestCase):
    def test_parity(self):
        from structure import depth_five_annotations
        a = r"\[2d_e=se/n,\qquad e\text{ even}.\]"
        b = a.replace(" even", " 为偶数")
        depth_five_annotations(a, b)
        for wrong in (b.replace("偶", "奇"), b.replace("se", "s"), b.replace("2d", "d")):
            with self.assertRaises(ValueError):
                depth_five_annotations(a, wrong)

    def test_interval_layers(self):
        from structure import depth_five_annotations
        a = r"\[d(I)=\#\{V\text{ layers in }I\}-\rho\#\{U\text{ layers in }I\}.\]"
        b = r"\[d(I)=\#\{I\text{ 中的 }V\text{ 层}\}-\rho\#\{I\text{ 中的 }U\text{ 层}\}.\]"
        depth_five_annotations(a, b)
        for wrong in (b.replace("U", "V"), b.replace("-", "+"), b.replace(r"\rho", r"\alpha")):
            with self.assertRaises(ValueError):
                depth_five_annotations(a, wrong)

    def test_same_neighbor_constraints(self):
        from structure import depth_five_annotations
        a = r"\begin{tikzpicture}\draw (P)--(Q);\node{Two independent labels\\$n^2$ choices};\end{tikzpicture}"
        b = a.replace(r"Two independent labels\\$n^2$ choices", r"两个独立的标号\\有 $n^2$ 种选择")
        depth_five_annotations(a, b)
        for wrong in (b.replace("(Q)", "(R)"), b.replace("n^2", "n"), b.replace("两个", "一个")):
            with self.assertRaises(ValueError):
                depth_five_annotations(a, wrong)

    def test_journal_preprint_locators(self):
        from structure import depth_five_annotations
        a = r"\cite[Theorems~16 and~29 of the cited author version]{AGKST}"
        b = r"\cite[所引作者版本定理~16 和~29]{AGKST}"
        depth_five_annotations(a, b)
        for wrong in (b.replace("16", "6"), b.replace("29", "28"), b.replace("AGKST", "AGKS")):
            with self.assertRaises(ValueError):
                depth_five_annotations(a, wrong)


class PpadChecks(unittest.TestCase):
    def test_gate_conditions(self):
        from structure import ppad_annotations
        a = r"\[(x_a\geq1-\eps\ \text{or}\ x_b\geq1-\eps)\Longrightarrow x_z\geq1-\eps.\]"
        b = a.replace("or", "或")
        ppad_annotations(a, b)
        for wrong in (b.replace("或", "且"), b.replace("geq", "gt"), b.replace("x_z", "x_a")):
            with self.assertRaises(ValueError):
                ppad_annotations(a, wrong)

    def test_global_quantifier(self):
        from structure import ppad_annotations
        a = r"\[j_\alpha<t\text{ for every }\alpha\in S\]"
        b = r"\[\text{对每个 }\alpha\in S\text{ 都有 }j_\alpha<t\]"
        ppad_annotations(a, b)
        for wrong in (b.replace("每个", "某个"), b.replace("<", ">"), b.replace("_", "^")):
            with self.assertRaises(ValueError):
                ppad_annotations(a, wrong)

    def test_tape_order(self):
        from structure import ppad_annotations
        a = r"\begin{tabular}{ll}copy $B_j$ to $A_j$ & erase $A_j$ \\\end{tabular}"
        b = r"\begin{tabular}{ll}将 $B_j$ 复制到 $A_j$ & 擦除 $A_j$ \\\end{tabular}"
        ppad_annotations(a, b)
        for wrong in (b.replace("擦除", "填入"), b.replace("B_", "A_"), b.replace("j", "i")):
            with self.assertRaises(ValueError):
                ppad_annotations(a, wrong)

    def test_local_program_reads(self):
        from structure import ppad_annotations
        a = r"\[\#\{\text{reads of external position }j\}\le C G_0/S_0\]"
        b = r"\[\#\{\text{对外部位置 }j\text{ 的读取}\}\le C G_0/S_0\]"
        ppad_annotations(a, b)
        for wrong in (b.replace("外", "内"), b.replace("le", "ge"), b.replace("S_0", "m")):
            with self.assertRaises(ValueError):
                ppad_annotations(a, wrong)

    def test_expander_locators(self):
        from structure import ppad_annotations
        a = r"\cite[Section~III-A, Lemma~5 and Theorem~6]{Zemor2001}"
        b = r"\cite[第~III-A 节、引理~5 和定理~6]{Zemor2001}"
        ppad_annotations(a, b)
        for wrong in (b.replace("III", "II"), b.replace("引理", "定理"), b.replace("6", "7")):
            with self.assertRaises(ValueError):
                ppad_annotations(a, wrong)


class OneTape(unittest.TestCase):
    def test_schedule(self):
        from structure import one_tape_schedule
        a = r"""\begin{tabbing}\textbf{for} $i=1,\ldots,N$:\\
        \>\> $\Add(A_i,-s',q_A)$ \quad (retain $c$ across this call)
        \end{tabbing}"""
        b = r"""\begin{tabbing}\textbf{依次对} $i=1,\ldots,N$\textbf{执行}\\
        \>\> $\Add(A_i,-s',q_A)$ \quad （跨此次调用保留 $c$）
        \end{tabbing}"""
        one_tape_schedule(a, b)
        for wrong in (b+b, "", b.replace(r"\>", "", 1), b.replace("-", ""),
                      b.replace("保留", "释放"), b.replace("$c$", "$u$")):
            with self.assertRaises(ValueError):
                one_tape_schedule(a, wrong)


class Sampling(unittest.TestCase):
    def test_locators(self):
        from logconcave import compare
        a = r"\citep[Theorem~1.1 and Corollary~1.4]{a}"
        b = r"\citep[定理~1.1 和推论~1.4]{a}"
        compare(a, b)
        for x in ("1.1", "推论", "a", "p"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "x"))

    def test_picture(self):
        from logconcave import compare
        a = r"\begin{tikzpicture}\draw[dashed] (a)--node[below] {supplies center} (b);\end{tikzpicture}"
        b = a.replace("supplies center", "提供中心")
        compare(a, b)
        for x in ("dashed", "中心", "below", "(a)"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, ""))

    def test_children(self):
        from logconcave import compare
        a = r"\text{term of }E_f\text{ in an }\mathsf S\text{ parent}"
        b = r"\mathsf S\text{ 型父例程中 }E_f\text{ 的项}"
        compare(a, b)
        for x in ("父", "S", "E_f"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))


class Regression(unittest.TestCase):
    def test_localization(self):
        from regression import compare
        a = r"\cite[Lemmas~3.5 and~5.1, pp.~230--231 and~236]{Drury1984}"
        b = r"\cite[引理~3.5 和~5.1，第~230--231、236 页]{Drury1984}"
        compare(a, b)
        for x in ("3.5", "引理", "231", "236", "Drury"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "x"))

    def test_drawing(self):
        from regression import compare
        a = r"\begin{tikzpicture}\node (x) {Exact ellipsoid support};\draw[arrow] (x)--(y);\end{tikzpicture}"
        b = a.replace("Exact ellipsoid support", "精确的椭球支集")
        compare(a, b)
        for x in ("arrow", "支集", "(y)"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, ""))

    def test_qualifiers(self):
        from regression import compare
        a = r"\text{if this limit exists and is finite}"
        b = r"\text{若此极限存在且有限}"
        compare(a, b)
        with self.assertRaises(ValueError):
            compare(a, b.replace("且有限", ""))


class Replicas(unittest.TestCase):
    def test_pages_and_citation_keys(self):
        from replicas import compare
        a = r"\cite[Definition~2.10 and Theorem~3.1, pp.~423 and 426--427]{Federer1959}"
        b = r"\cite[定义~2.10 和定理~3.1，第~423、426--427 页]{Federer1959}"
        compare(a, b)
        for x in ("2.10", "定理", "423", "427", "1959"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))

    def test_condition_and_angle(self):
        from replicas import compare
        a = r"\text{conditionally on }\mathbf X\quad\text{angular error}"
        b = r"\text{条件为 }\mathbf X\quad\text{角误差}"
        compare(a, b)
        for x in ("条件", "角误差"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))

    def test_state_and_history(self):
        from replicas import compare
        a = r"\begin{tabular}{ll}Haar frame & Current state \\ Stiefel incidence & Full history \\\end{tabular}"
        b = r"\begin{tabular}{ll}Haar 标架 & 当前状态 \\ Stiefel 关联 & 全部历史 \\\end{tabular}"
        compare(a, b)
        for x in ("当前状态", "Haar", "Stiefel", "全部历史"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))


class Localization(unittest.TestCase):
    def test_numbered_locator(self):
        from localization import compare
        a = r"\cite[Section~V, Equation~(22), pp.~33--34]{Kraft1949}"
        b = r"\cite[第~V 节，式~(22)，第~33--34 页]{Kraft1949}"
        compare(a, b)
        for x in ("V", "式", "22", "34", "1949"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))
        with self.assertRaises(ValueError):
            compare(a.replace("22", "12"), b)

    def test_quantifier_and_relative_depth(self):
        from localization import compare
        a = r"\text{for every descendant $V$ at relative depth $j\ge0$}"
        b = r"\text{对每个后代 $V$，其相对深度为 $j\ge0$}"
        compare(a, b)
        for x in ("每个", "V", "相对", r"\ge"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))

    def test_priors_and_sections(self):
        from localization import compare
        a = (r"\begin{tabular}{ll}The cube-chart prior & Maximum score (Section~\ref{m})\\"
             r"The uniform spherical prior & Side projection (Section~\ref{s})\\\end{tabular}")
        b = (r"\begin{tabular}{ll}立方体坐标图先验 & 最大得分（第~\ref{m} 节）\\"
             r"球面均匀先验 & 辅助投影（第~\ref{s} 节）\\\end{tabular}")
        compare(a, b)
        for x in ("球面", "坐标图", "最大得分", "辅助投影", "{s}", "{m}"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))

    def test_covering_net(self):
        from localization import compare
        a = (r"\begin{tikzpicture}\node at (0,1) {One-dimensional covering net};"
             r"\node at (1,1) {Scale and index: $k$ bits};\end{tikzpicture}")
        b = (r"\begin{tikzpicture}\node at (0,1) {一维覆盖网};"
             r"\node at (1,1) {尺度与索引共需 $k$ 比特};\end{tikzpicture}")
        compare(a, b)
        for x in ("一维", "比特", "索引", "(0,1)", "$k$"):
            with self.assertRaises(ValueError):
                compare(a, b.replace(x, "X"))


class CapProjection(unittest.TestCase):
    def test_reference_context(self):
        from cap_projection import compare
        en = r"\cite[Section~5.2, Theorem~5.20(b), pp.~98--99]{SchnaubeltFA2025}"
        zh = r"\cite[第~5.2 节，定理~5.20(b)，第~98--99 页]{SchnaubeltFA2025}"
        compare(en, zh)
        for part in ("5.20(b)", "99", "2025"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "0"))
        with self.assertRaises(ValueError):
            compare(en.replace("(b)", "(c)"), zh)

    def test_support_sufficiency(self):
        from cap_projection import compare
        en = r"R(X,y)=0 \quad\hbox{if}\quad \norm{y-Xz}>\norm X_{\mathrm{op}}\rho"
        zh = en.replace("if", "只要")
        compare(en, zh)
        with self.assertRaises(ValueError):
            compare(en, zh.replace("只要", "当且仅当"))

    def test_order_interval(self):
        from cap_projection import compare
        en = r"u\le v\text{ a.e. for some }v\in\mathcal C_K"
        zh = r"\text{存在 }v\in\mathcal C_K\text{ 使得 }u\le v\text{ 几乎处处成立}"
        compare(en, zh)
        for part in ("存在", r"\le", "K", "几乎"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, ""))

    def test_projection_support_and_level(self):
        from cap_projection import compare
        en = r"g_X(z)=0\text{ for }\norm z>1,\quad \sum_{i\text{ at level }j}"
        zh = r"\text{当 }\norm z>1\text{ 时 }g_X(z)=0,\quad \sum_{i\text{ 位于第 }j\text{ 层}}"
        compare(en, zh)
        for part in (">", "0", "j", "层"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "2"))

    def test_forward_vs_backward(self):
        from cap_projection import compare
        en = (r"\begin{tabular}{ll}Positive cap domination & Forward propagation of joint "
              r"signal--state laws; one final sum over stopping indices\\\end{tabular}")
        zh = (r"\begin{tabular}{ll}球冠测度的正控制 & 正向传递信号与状态的联合分布，"
              r"最后对停止序号求和一次\\\end{tabular}")
        compare(en, zh)
        for part in ("正向", "一次", "球冠"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "反向"))


class RowReplacement(unittest.TestCase):
    def test_comparison_locators(self):
        from replacement import compare
        en = r"\cite[Lemma~3.6 and Equations~(13)--(18)]{Austin2020}"
        zh = r"\cite[引理~3.6 及式~(13)--(18)]{Austin2020}"
        compare(en, zh)
        for part in ("3.6", "(13)", "(18)", "Austin"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "5"))
        with self.assertRaises(ValueError):
            compare(en.replace("3.6", "3.5"), zh)

    def test_shared_row_conditions(self):
        from replacement import compare
        en = r"\text{almost surely under the actual law}"
        zh = r"\text{在实际分布下几乎必然成立}"
        compare(en, zh)
        for part in ("实际", "几乎"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "独立"))
        en = r"\text{for \(F\)-almost every \(s\)}"
        zh = r"\text{对 \(F\) 几乎处处的 \(s\) 成立}"
        compare(en, zh)
        for part in ("F", "s", "几乎处处"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "所有"))

    def test_independence_and_cases(self):
        from replacement import compare
        en = r"G \text{ independent of }(S,V),\quad 0,\text{otherwise}"
        zh = r"G \text{ 独立于 }(S,V),\quad 0,\text{其他情形}"
        compare(en, zh)
        with self.assertRaises(ValueError):
            compare(en, zh.replace("独立", "依赖"))
        with self.assertRaises(ValueError):
            compare(en, zh.replace("其他", "这些"))

    def test_row_roles(self):
        from replacement import compare
        en = (r"\begin{tabular}{lcccc}Comparison & Total rows & Actual rows & Fresh rows & Moment\\"
              r"One level & \(m\) & \(k\) & \(j=m-k\) & \(q\)\\"
              r"Two labels & \(k\) & \(n\) & \(l=k-n\) & \(q\)\\\end{tabular}")
        zh = (r"\begin{tabular}{lcccc}比较方法 & 总行数 & 实际行数 & 新行数 & 矩阶数\\"
              r"单层 & \(m\) & \(k\) & \(j=m-k\) & \(q\)\\"
              r"双标签 & \(k\) & \(n\) & \(l=k-n\) & \(q\)\\\end{tabular}")
        compare(en, zh)
        for part in ("实际行数", "单层", "双标签", "m-k", "k-n", "q"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "0"))


class Subsphere(unittest.TestCase):
    def test_normalized_law_locators(self):
        from subsphere import compare
        en = r"\cite[Section~8, Theorem~4 and Corollary~1]{Mezzadri2007}"
        zh = r"\cite[第~8 节，定理~4 和推论~1]{Mezzadri2007}"
        compare(en, zh)
        for part in ("8", "4", "1", "Mezzadri"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "5"))
        with self.assertRaises(ValueError):
            compare(en.replace("Corollary~1", "Corollary~2"), zh)

    def test_beta_and_dimension_conditions(self):
        from subsphere import compare
        en = r"\text{if }q<A,\quad \text{for every }s\in S^{d-1}"
        zh = r"\text{若 }q<A,\quad \text{对每个 }s\in S^{d-1}"
        compare(en, zh)
        for part in ("若", "对每个"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "存在"))

    def test_success_and_output(self):
        from subsphere import compare
        en = r"\mathrm{success}\quad \mathrm{output}\quad\text{current state}"
        zh = r"\text{成功}\quad \text{输出}\quad\text{当前状态}"
        compare(en, zh)
        for part in ("成功", "输出", "当前状态"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "其他"))

    def test_residual_diagram(self):
        from subsphere import compare
        en = (r"\begin{tikzpicture}\draw (0,0) -- (1.6,1.2) node[midway,right=5pt] "
              r"{\(\rho v\in K\)};\node {uniform residual\\direction in \(K\)};\end{tikzpicture}")
        zh = (r"\begin{tikzpicture}\draw (0,0) -- (1.6,1.2) node[midway,right=16pt] "
              r"{\(\rho v\in K\)};\node {\(K\) 中均匀分布的\\残差方向};\end{tikzpicture}")
        compare(en, zh)
        for part in ("16pt", "1.6", "1.2", "残差方向", "K"):
            with self.assertRaises(ValueError):
                compare(en, zh.replace(part, "误"))


class Crossing(unittest.TestCase):
    def test_local_order(self):
        from structure import crossing_paper as compare
        a = r"\[1, e\text{ precedes }f,\quad-1, f\text{ precedes }e.\]"
        b = a.replace(" precedes ", " 先于 ")
        compare("sample", a, b)
        for x,y in (("先于","晚于"), ("-1","1"), ("f","g")):
            with self.assertRaises(ValueError):
                compare("sample", a, b.replace(x,y))

    def test_caption_and_spoke(self):
        from structure import crossing_paper as compare
        a = r"\begin{tikzpicture}\draw[->](1,2)--(0,3);\node at (0,0) {left shift};\end{tikzpicture}\caption{At $u_4$}"
        b = a.replace("left shift","左移").replace("At ","位于 ")
        compare("figure", a, b)
        for x,y in (("左","右"), ("(0,3)","(0,4)"), ("->","<-"), ("u_4","u_5")):
            with self.assertRaises(ValueError):
                compare("figure", a, b.replace(x,y))

    def test_citation_order(self):
        from structure import crossing_paper as compare
        a = r"\cite[Section~4]{BipartiteCompanion} and \cite{Tutte1970}"
        b = r"\cite[第~4 节]{BipartiteCompanion} 和 \cite{Tutte1970}"
        compare("sample", a, b)
        for x,y in (("4","5"), ("第~4 节","定理~4"), ("Tutte1970","Guy1960")):
            with self.assertRaises(ValueError):
                compare("sample", a, b.replace(x,y))


class BipartiteCrossing(unittest.TestCase):
    def test_divisibility(self):
        from structure import bipartite_paper as compare
        a = r"\[(\xi-t_j)^q\quad\text{divides }\Delta_h(\xi).\]"
        b = a.replace("divides ", "整除 ")
        compare("sample", a, b)
        for x,y in (("整除","不整除"), ("-","+"), ("^q","^p")):
            with self.assertRaises(ValueError):
                compare("sample", a, b.replace(x,y))

    def test_grid(self):
        from structure import bipartite_paper as compare
        a = (r"\begin{tikzpicture}\draw (4,2)--(1,1);"
             r"\node at (2,2) {$q<p\le4$:\\first remove row $p=4$,\\then column $q=1$.};\end{tikzpicture}")
        b = (r"\begin{tikzpicture}\draw (4,2)--(1,1);"
             r"\node at (2,2) {若 $q<p\le4$，先删去行 $p=4$，\\再删去列 $q=1$。};\end{tikzpicture}")
        compare("fig", a, b)
        for x,y in (("行","列"), ("q=1","q=2"), ("(4,2)","(4,3)")):
            with self.assertRaises(ValueError):
                compare("fig", a, b.replace(x,y))

    def test_chord_note(self):
        from structure import bipartite_paper as compare
        a = (r"\begin{tikzpicture}\node at (0,-1.92) "
             r"{Transverse chords:\\signed intersection $+1$.};\end{tikzpicture}")
        b = (r"\begin{tikzpicture}\node at (0,-2.34) "
             r"{两弦横截相交\\带符号交数为 $+1$。};\end{tikzpicture}")
        compare("fig", a, b)
        for x, y in (("-2.34", "-1.92"), ("+1", "-1")):
            with self.assertRaises(ValueError):
                compare("fig", a, b.replace(x, y))

    def test_citation(self):
        from structure import bipartite_paper as compare
        a = r"\cite[Section~3, equations~(6)--(7)]{Kleitman1970}"
        b = r"\cite[第~3 节，式~(6)--(7)]{Kleitman1970}"
        compare("article", a, b)
        for x,y in (("3","4"), ("(6)","(8)"), ("1970","1971")):
            with self.assertRaises(ValueError):
                compare("article", a, b.replace(x,y))


class Hindman(unittest.TestCase):
    def test_weights(self):
        from structure import hindman_paper as compare
        a = r"\[p^{A+B}-1,\quad \mathcal T_p\text{ fails}.\]"
        b = a.replace(" fails", " 不成立")
        compare("sections/03_arithmetic.tex", a, b)
        for x,y in (("不",""), ("+","-"), ("T_p","T_q")):
            with self.assertRaises(ValueError):
                compare("sections/03_arithmetic.tex", a, b.replace(x,y))

    def test_proof_map(self):
        from structure import hindman_paper as compare
        a = r"\begin{tikzpicture}\node (w) {Weighted counts and bounded models\\Section~\ref{sec:arithmetic}};\draw (w) -- (x);\end{tikzpicture}"
        b = a.replace("Weighted counts and bounded models", "加权计数与有界模型").replace(
            r"Section~\ref{sec:arithmetic}", r"第~\ref{sec:arithmetic} 节")
        compare("sections/01_introduction.tex", a, b)
        for x,y in (("arithmetic","alignment"), ("有界","无界"), ("(x)","(w)")):
            with self.assertRaises(ValueError):
                compare("sections/01_introduction.tex", a, b.replace(x,y))

    def test_locators(self):
        from structure import hindman_paper as compare
        a = "\\cite[Theorem~1.4 and\nCorollary~1.5]{Moreira}"
        b = r"\cite[定理~1.4 和推论~1.5]{Moreira}"
        compare("sections/01_introduction.tex", a, b)
        for x,y in (("1.5","1.6"), ("推论","引理"), ("Moreira","Alweiss")):
            with self.assertRaises(ValueError):
                compare("sections/01_introduction.tex", a, b.replace(x,y))


class RyserCover(unittest.TestCase):
    def test_map(self):
        from structure import cover_paper as compare
        a = r"\begin{tikzpicture}\node at (1.3,0) {Special vertex in $V_d$};\end{tikzpicture}"
        b = a.replace("Special vertex in $V_d$","$V_d$ 中的特殊顶点")
        compare("figures/two-coordinates.tex",a,b)
        for x,y in (("特殊","普通"), ("V_d","V_c"), ("1.3","1.5")):
            with self.assertRaises(ValueError):
                compare("figures/two-coordinates.tex",a,b.replace(x,y))

    def test_extract(self):
        from structure import cover_paper as compare
        a = r"\item $u$ and $v$ \cite[Section 4, Lemma 11 and Proposition 12]{Gowers1998}"
        b = r"\item $u$ 与 $v$ \cite[第~4 节，引理~11 和命题~12]{Gowers1998}"
        compare("incidence.tex",a,b)
        for x,y in (("11","10"), ("12","13"), (r"\item",""), ("u$ 与 $v","v$ 与 $u")):
            with self.assertRaises(ValueError):
                compare("incidence.tex",a,b.replace(x,y))

    def test_lines(self):
        from structure import cover_paper as compare
        a = r"\[|F\cap P_0|\leq H_0\text{for every }F\in\mathcal F\text{ which is not one of the tuple lines}.\]"
        b = r"\[|F\cap P_0|\leq H_0\text{对每个 }F\in\mathcal F\text{ 且不属于该元组中的直线}.\]"
        compare("linecover.tex",a,b)
        for x,y in (("不",""), ("每个","某个"), ("H_0","H_1"), (r"\leq",r"\geq")):
            with self.assertRaises(ValueError):
                compare("linecover.tex",a,b.replace(x,y))


class Ryser(unittest.TestCase):
    def test_merge(self):
        from structure import ryser_paper as compare
        a = r"\begin{tikzpicture}\node at (1.3,0) {$q-4$ blocks};\end{tikzpicture}"
        b = a.replace("blocks","个块")
        compare("figures/merge-split.tex",a,b)
        for x,y in (("个块","个合并块"), ("q-4","q+4"), ("1.3","1.5")):
            with self.assertRaises(ValueError):
                compare("figures/merge-split.tex",a,b.replace(x,y))

    def test_rx_order(self):
        from structure import ryser_paper as compare
        a = r"\item $u_1$ and $u_3$ \cite[Section~4, proof of Theorem~10, part~II]{a}"
        b = r"\item $u_1$ 与 $u_3$ \cite[第~4 节，定理~10 的证明第~II 部分]{a}"
        compare("deletion.tex",a,b)
        for x,y in (("10","11"), ("II","I"), (r"\item",""), ("1$ 与 $u_3","3$ 与 $u_1")):
            with self.assertRaises(ValueError):
                compare("deletion.tex",a,b.replace(x,y))

    def test_cylinder(self):
        from structure import ryser_paper as compare
        a = r"\[\Prb(\mathcal A,\hbox{ prescribed choices in }s\hbox{ slots}\mid M)\le(K_*/q)^s.\]"
        b = r"\[\Prb(\mathcal A,\hbox{ 在 }s\hbox{ 个槽位中作出指定选择}\mid M)\le(K_*/q)^s.\]"
        compare("selection.tex",a,b)
        for x,y in (("指定",""), ("^s","^t"), (r"\mid M",r"\mid N"), (r"\le",r"\ge")):
            with self.assertRaises(ValueError):
                compare("selection.tex",a,b.replace(x,y))


class Sidorenko(unittest.TestCase):
    def test_bit_tables(self):
        from structure import sid_paper as compare
        a = r"\begin{tabular}{cc@{\qquad}ll}Position&Value&&\\1&0&$0,1$&$9$\end{tabular}"
        b = a.replace("Position&Value","位置&取值")
        compare("sections/complex.tex",a,b)
        for x,y in (("1&0","0&1"), ("0,1","1,0"), ("9","8"), ("位置","取值")):
            with self.assertRaises(ValueError):
                compare("sections/complex.tex",a,b.replace(x,y))

    def test_qualifier_and_locator(self):
        from structure import sid_paper as compare
        a = r"\[Q\text{ and }Q-L\text{ are nonsingular}\] \cite[Section~2.6, Lemma~2.4]{a}"
        b = r"\[Q\text{ 和 }Q-L\text{ 均非奇异}\] \cite[第~2.6 节，引理~2.4]{a}"
        compare("sections/transverse.tex",a,b)
        for x,y in (("非",""), ("Q-L","L-Q"), ("2.6","2.5")):
            with self.assertRaises(ValueError):
                compare("sections/transverse.tex",a,b.replace(x,y))

    def test_two_outer_labels(self):
        from structure import sid_paper as compare
        a = (r"\begin{tikzpicture}\node[blue!60!black] at (-2.4,1.35) {$U_e$};"
             r"\node[orange!70!black] at (2.4,1.35) {$U_f$};\end{tikzpicture}")
        b = a.replace("1.35","1.62")
        compare("figures/corner-activation.tex",a,b)
        for x,y in (("1.62","1.35"), ("-2.4","2.4"), ("U_e","U_f")):
            with self.assertRaises(ValueError):
                compare("figures/corner-activation.tex",a,b.replace(x,y))

    def test_dependency_figure(self):
        from structure import sid_paper as compare
        a = r"\begin{tikzpicture}\node at (0,1) {Rank-layer limit\\Lemma~\ref{lem:rank-layer}};\end{tikzpicture}"
        b = a.replace("Rank-layer limit","秩层极限").replace("Lemma","引理")
        compare("figures/proof-overview.tex",a,b)
        for x,y in (("秩层","秩"), ("0,1","1,0"), ("lem:","eq:")):
            with self.assertRaises(ValueError):
                compare("figures/proof-overview.tex",a,b.replace(x,y))


class WeakPinnedDistances(unittest.TestCase):
    def test_complement(self):
        from structure import pin_paper as check
        a = (r"\begin{tikzpicture}\node at (1,2) {Giant $G$};"
             r"\node at (2,3) {$\{6,7,8\}$};\node at (3,3) {$\{6,7,8\}$};\end{tikzpicture}")
        b = a.replace("Giant", "巨胞")
        check("figures/giant.tex",a,b)
        for old,new in (("3,3","4,3"), ("6,7,8","6,8"), ("巨胞","余集")):
            with self.assertRaises(ValueError):
                check("figures/giant.tex",a,b.replace(old,new,1))

    def test_marginals(self):
        from structure import pin_paper as check
        a = r"\begin{tabular}{ll}\hline $q$ & $q_X$ and $q_Y$ \\ \hline\end{tabular}"
        b = a.replace("and","和")
        check("sections/extremal.tex",a,b)
        for old,new in (("$ & $q_X$","$ $q_X$ &"), ("q_X","q_Y"), ("ll","lc"), (r"\hline","")):
            with self.assertRaises(ValueError):
                check("sections/extremal.tex",a,b.replace(old,new,1))

    def test_giant(self):
        from structure import pin_paper as check
        a = r"$g(r)=\1_{\{G(r)\text{ exists}\}}$"
        b = a.replace("exists","存在")
        check("sections/hierarchies.tex",a,b)
        for old,new in (("存在","不存在"), ("G(r)","G(t)")):
            with self.assertRaises(ValueError):
                check("sections/hierarchies.tex",a,b.replace(old,new))

    def test_convergence(self):
        from structure import pin_paper as check
        a = r"\cite[Theorem~3.2]{WeakCompactness} \[ X_k\to0\text{ in probability}. \]"
        b = a.replace("Theorem","定理").replace(" in probability","（依概率收敛）")
        check("sections/bounded.tex",a,b)
        for old,new in (("依概率","几乎必然"), ("3.2","4.2"), ("to0","to1")):
            with self.assertRaises(ValueError):
                check("sections/bounded.tex",a,b.replace(old,new))


class UnitDistances(unittest.TestCase):
    def test_incidence_types(self):
        from structure import unit_paper as check
        a = r"\begin{lemma}\label{inc:matching} $z$ \end{lemma} \Cref{inc:piece}"
        check("sections/01-incidence.tex",a,a)
        for old,new in (("lemma","theorem"), ("inc:piece","inc:matching"), ("z","y")):
            with self.assertRaises(ValueError):
                check("sections/01-incidence.tex",a,a.replace(old,new))

    def test_strict_cross(self):
        from structure import unit_paper as check
        a = r"\[ R_y=\{(a',b'):\text{exactly one of }a'=a\text{ and }b'=b\text{ holds}\}. \]"
        b = r"\[ R_y=\{(a',b'):\text{在 }a'=a\text{ 和 }b'=b\text{ 中恰有一式成立}\}. \]"
        check("sections/03-heights.tex",a,b)
        for old,new in (("恰有","至少有"), ("=b",r"\ne b"), ("a'=a","a'=b")):
            with self.assertRaises(ValueError):
                check("sections/03-heights.tex",a,b.replace(old,new))

    def test_budgets(self):
        from structure import unit_paper as check
        a = r"\begin{tikzpicture}\node at (4.5,-1.1) {central window $J$};\end{tikzpicture}"
        b = a.replace("central window","中央窗口")
        check("figures/interval-budgets.tex",a,b)
        for old,new in (("窗口","区间"), ("-1.1","1.1"), ("J","T")):
            with self.assertRaises(ValueError):
                check("figures/interval-budgets.tex",a,b.replace(old,new))

    def test_locators(self):
        from structure import unit_paper as check
        a = r"\cite[Section~2, proof of Lemma~1]{Clarkson1987}"
        b = r"\cite[第~2 节，引理~1 的证明]{Clarkson1987}"
        check("sections/01-incidence.tex",a,b)
        for old,new in (("引理","定理"), ("~1","~2"), ("证明","陈述")):
            with self.assertRaises(ValueError):
                check("sections/01-incidence.tex",a,b.replace(old,new))


class BruhatIntervals(unittest.TestCase):
    def test_dihedral_table(self):
        from structure import kl_paper as check
        a = r"\begin{tabular}{c|c}$i$&never\\$j$&always\end{tabular}"
        b = a.replace("never", "从不").replace("always", "总是")
        check("03-dihedral.tex", a, b)
        for old, new in (("从不", "总是"), ("$j$", "$i$")):
            with self.assertRaises(ValueError):
                check("03-dihedral.tex", a, b.replace(old, new))

    def test_plane_endpoint(self):
        from structure import kl_paper as check
        a = r"\[ \text{upper endpoint of }e\ \le_D c \]"
        b = r"\[ e\text{ 的上端点}\ \le_D c \]"
        check("04-localization.tex", a, b)
        for old, new in (("上端点", "下端点"), ("le_D", "ge_D")):
            with self.assertRaises(ValueError):
                check("04-localization.tex", a, b.replace(old, new))

    def test_combined_locator(self):
        from structure import kl_paper as check
        a = r"\cite[Theorem~6.3, Corollary~6.5, and Proposition~7.1]{EW14}"
        b = r"\cite[定理~6.3、推论~6.5及命题~7.1]{EW14}"
        check("02-background.tex", a, b)
        with self.assertRaises(ValueError):
            check("02-background.tex", a, b.replace("6.5", "6.4"))

    def test_comparison_diagram(self):
        from structure import kl_paper as check
        a = r"\begin{tikzpicture}\node at (0,1){Hilbert comparison};\end{tikzpicture}"
        b = a.replace("Hilbert comparison", "希尔伯特级数的比较")
        check("figures/comparison-dependencies.tex", a, b)
        for old, new in (("级数", "空间"), ("0,1", "0,2")):
            with self.assertRaises(ValueError):
                check("figures/comparison-dependencies.tex", a, b.replace(old, new))


class ChromaticPositivity(unittest.TestCase):
    def test_coloring_predicates(self):
        from structure import chromatic_paper as check
        a = r"\[\sum_{f\text{ proper}}\prod_{I\text{ independent}}a_I\]"
        b = a.replace(" proper", " 为正常着色").replace(" independent", " 为独立集")
        check("sections/01-introduction.tex", a, b)
        for old, new in (("正常", "任意"), ("独立集", "团"), ("a_I", "a_J")):
            with self.assertRaises(ValueError):
                check("sections/01-introduction.tex", a, b.replace(old, new))

    def test_packet_sides(self):
        from structure import chromatic_paper as check
        a = r"\[\text{product states of exponent $y$ in $II$}\]"
        b = r"\[\text{$II$ 中指数为 $y$ 的乘积状态}\]"
        check("sections/06-witness.tex", a, b)
        for old, new in (("$II$", "$I$"), ("$y$", "$z$")):
            with self.assertRaises(ValueError):
                check("sections/06-witness.tex", a, b.replace(old, new))

    def test_combined_citations(self):
        from structure import chromatic_paper as check
        a = r"\cite[Section~2.4, Theorem~2]{KS11}"
        b = r"\cite[第~2.4 节、定理~2]{KS11}"
        check("sections/03-reordering.tex", a, b)
        with self.assertRaises(ValueError):
            check("sections/03-reordering.tex", a, b.replace("2.4", "2.3"))

    def test_bridge_level(self):
        from structure import chromatic_paper as check
        a = r"\begin{tikzpicture}\node at (7,-1.1) {level $2$};\end{tikzpicture}"
        b = a.replace("level $2$", "第 $2$ 层")
        check("sections/05-triangle.tex", a, b)
        for old, new in (("$2$", "$1$"), ("7,-1", "7,1")):
            with self.assertRaises(ValueError):
                check("sections/05-triangle.tex", a, b.replace(old, new))


class Ramsey5(unittest.TestCase):
    def test_point_set(self):
        from structure import ramsey5_paper as check
        a = r"\[z_x\ge .8z/q\quad\hbox{outside at most }Cq^{d+1}/z\hbox{ ambient points}\]"
        b = r"\[z_x\ge .8z/q\quad\hbox{除至多 }Cq^{d+1}/z\hbox{ 个环境空间中的点外}\]"
        check("predictor-score.tex", a, b)
        for old, new in (("至多", "至少"), ("d+1", "d-1"), (".8", ".9")):
            with self.assertRaises(ValueError):
                check("predictor-score.tex", a, b.replace(old, new))

    def test_lifts(self):
        from structure import ramsey5_paper as check
        a = r"\[\text{nonzero projective restrictions with at least \(l\) lifts in \(U_T\)}\]"
        b = r"\[\text{至少有 \(l\) 个提升属于 \(U_T\) 的非零射影限制}\]"
        check("predictor-setup.tex", a, b)
        for old, new in (("至少", "至多"), ("U_T", "U_S")):
            with self.assertRaises(ValueError):
                check("predictor-setup.tex", a, b.replace(old, new))

    def test_locator(self):
        from structure import ramsey5_paper as check
        a = r"\cite[Theorem~2.1 and Lemma~2.2]{A}"
        b = r"\cite[定理~2.1 和 引理~2.2]{A}"
        check("introduction.tex", a, b)
        with self.assertRaises(ValueError):
            check("introduction.tex", a, b.replace("2.1", "2.2"))

    def test_pivot(self):
        from structure import ramsey5_paper as check
        a = r"\begin{tikzpicture}\node at (3.7,-2) {Later windows\\inherit $(U_A,U_B')$};\end{tikzpicture}"
        b = a.replace(r"Later windows\\inherit", r"较晚的窗口\\继承")
        check("compression-tree.tex", a, b)
        for old, new in (("U_B'", "U_B"), ("较晚", "较早"), ("3.7", "-3.7")):
            with self.assertRaises(ValueError):
                check("compression-tree.tex", a, b.replace(old, new))


class FixedRamsey(unittest.TestCase):
    def test_loader(self):
        from structure import fixed_ramsey_loader as check
        a = (r"\bibliographystyle{plain}" + "\n" +
             r"\AddToHook{cmd/thebibliography/after}{\setlength{\itemsep}{2pt}}" + "\n" +
             r"\bibliography{references}")
        self.assertEqual(check(a), a)
        for b in (a.replace("plain", "alpha"), a + "\nText", a.replace("2pt", "4pt")):
            with self.assertRaises(ValueError):
                check(b)

    def test_event(self):
        from structure import fixed_ramsey_paper as check
        a = r"\[X_H=1_{\{H\cap X_x\text{ empty in the batch}\}}-b_x\]"
        b = r"\[X_H=1_{\{H\cap X_x\text{ 在该批中未被命中}\}}-b_x\]"
        check("score.tex", a, b)
        for old, new in (("未", "已"), ("X_x", "X_y"), ("-b_x", "+b_x")):
            with self.assertRaises(ValueError):
                check("score.tex", a, b.replace(old, new))

    def test_domain(self):
        from structure import fixed_ramsey_paper as check
        a = r"\[|\text{domain of }F_i\text{ given }\mathsf C|\le Cq^d e^\Delta\]"
        b = r"\[|F_i\text{ 在给定 }\mathsf C\text{ 时的取值域}|\le Cq^d e^\Delta\]"
        check("mark.tex", a, b)
        for old, new in (("F_i", "F_j"), ("给定", "未给定"), (r"\le", r"\ge")):
            with self.assertRaises(ValueError):
                check("mark.tex", a, b.replace(old, new))

    def test_proof_locator(self):
        from structure import fixed_ramsey_paper as check
        a = r"\cite[proof of Proposition~2.1]{ref}"
        b = r"\cite[命题~2.1 的证明]{ref}"
        check("introduction.tex", a, b)
        with self.assertRaises(ValueError):
            check("introduction.tex", a, b.replace(" 的证明", ""))

    def test_edge(self):
        from structure import fixed_ramsey_paper as check
        a = (r"\begin{tikzpicture}\draw[->] (pivot) -- node[above left] "
             r"{test from \(B\)} (left);\end{tikzpicture}")
        b = a.replace(r"test from \(B\)", r"由 \(B\) 作检验")
        check("tree.tex", a, b)
        for old, new in (("作检验", "作描述"), ("B", "A"), ("left", "right")):
            with self.assertRaises(ValueError):
                check("tree.tex", a, b.replace(old, new))


class Hypercube(unittest.TestCase):
    def test_predicate(self):
        from structure import hypercube_paper as check
        a = r"\[ \Pr(\text{at least }n\text{ disjoint failed sets}) \le e^{-c_2kn/2} \]"
        b = r"\[ \Pr(\text{至少有 }n\text{ 个互不相交的失败集}) \le e^{-c_2kn/2} \]"
        check("bins.tex", a, b)
        for old, new in (("至少", "至多"), ("n", "n+1"), ("-c", "+c"), ("互不相交", "相交")):
            with self.assertRaises(ValueError):
                check("bins.tex", a, b.replace(old, new))

    def test_locator(self):
        from structure import hypercube_paper as check
        a = r"\cite[Lemma~4.3 and Section~7]{ref}"
        b = r"\cite[引理~4.3 和第~7 节]{ref}"
        check("intro.tex", a, b)
        with self.assertRaises(ValueError):
            check("intro.tex", a, b.replace("7", "8"))

    def test_inputs(self):
        from structure import hypercube_paper as check
        a = r"\input{sections/02-reduction-and-notation.tex}"
        check("sections/proof-inputs.tex", a, a)
        with self.assertRaises(ValueError):
            check("sections/proof-inputs.tex", a, a + a)

    def test_edge(self):
        from structure import hypercube_paper as check
        a = r"""\begin{tikzpicture}\draw[arrow] (fresh) -- (iid)
  node[midway,right=3pt,note]
  {First weaken \(\mathcal G\) to \(\mathcal T\), then compare slots\\
   Lemma~\ref{lem:late-classes-cells}};\end{tikzpicture}"""
        b = a.replace("First weaken", "先将").replace(" to ", " 弱化为 ").replace(
            ", then compare slots", "，再比较槽位").replace("Lemma", "引理")
        check("fig.tex", a, b)
        for old, new in (("iid", "fresh"), ("弱化", "加强"), ("T", "U")):
            with self.assertRaises(ValueError):
                check("fig.tex", a, b.replace(old, new))

    def test_rows(self):
        from structure import hypercube_paper as check
        a = r"Term & \(Q_n\) \\"
        b = r"术语 & \(Q_n\) \\"
        check("regime-table.tex", a, b)
        with self.assertRaises(ValueError):
            check("regime-table.tex", a, b.replace("&", ""))


class DiscreteConvexity(unittest.TestCase):
    @staticmethod
    def check(a, b):
        from structure import thin_tree_paper, discrete_convexity_words
        thin_tree_paper("sample.tex", a, b, discrete_convexity_words)

    def test_exceptional(self):
        a = r"\[E_k=\{S:S\nsubseteq D\text{ for all }D\in\mathcal D\}.\]"
        b = a.replace(" for all ", " 对所有 ")
        self.check(a, b)
        for x, y in (("所有", "某个"), ("nsubseteq", "subseteq"), ("E_k", "E_2")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_coupling(self):
        a = (r"\begin{tikzpicture}\node at (-0.4,3) {row 1};\node at (1,2) {\scriptsize 0};"
             r"\node at (0,-0.1) {$1-3p$};\end{tikzpicture}")
        b = a.replace("row 1", "第 1 行")
        self.check(a, b)
        for x, y in (("1 行", "2 行"), ("-0.4", "0.4"), ("1-3p", "3p"), ("size 0", "size 1")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_distinct(self):
        a = r"\[W_t=\sum_{e_1,\ldots,e_t\ \text{distinct}}\rho^{|e_1\cup\cdots\cup e_t|}.\]"
        b = a.replace("distinct", "两两不同")
        self.check(a, b)
        for x, y in (("不同", "相同"), ("cup", "cap"), ("rho", "pi")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_locator(self):
        a = r"See \cite[Corollary~3.5, footnote~3]{Park26}."
        b = r"见文献~\cite[推论~3.5，脚注~3]{Park26}。"
        self.check(a, b)
        for x, y in (("脚注~3", "脚注~4"), ("3.5", "3.4"), ("Park", "Li")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))


class SecondKahnKalai(unittest.TestCase):
    @staticmethod
    def check(a, b):
        from structure import thin_tree_paper, second_kahn_kalai_words
        thin_tree_paper("sample.tex", a, b, second_kahn_kalai_words)

    def test_tree_path(self):
        a = r"\[\PP(\UU(P)\subseteq W\text{ for some path }P\text{ of }\TT)\ge\tfrac23.\]"
        b = r"\[\PP(\UU(P)\subseteq W\text{，其中 }P\text{ 是 }\TT\text{ 的某条路径})\ge\tfrac23.\]"
        self.check(a, b)
        for x, y in (("某条", "每条"), ("subseteq", "supseteq"), ("23", "32")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_posterior(self):
        a = r"\[\ind_{\{\mathrm{target}=b,\ Z(Y)\ge\ee^{-10m}\}}f(W)\]"
        b = a.replace(r"\mathrm{target}", r"\text{目标}")
        self.check(a, b)
        for x, y in (("目标", "来源"), ("-10m", "10m"), ("f(W)", "f(Y)")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_incoming_label(self):
        a = (r"\begin{tikzpicture}\node at (0,0) {Every label below $b$ avoids $A_v(b)$.};"
             r"\draw[->] (b)--(b1);\end{tikzpicture}")
        b = a.replace("Every label below $b$ avoids $A_v(b)$.", "$b$ 下方的每个标号都与 $A_v(b)$ 不交。")
        self.check(a, b)
        for x, y in (("不交", "相交"), ("b1", "v"), ("A_v", "A_b")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_pruning(self):
        a = r"\[\sum_{b\ \mathrm{bad}}t_{vb}(W)>\epsilon_s.\]"
        b = a.replace(r"\mathrm{bad}", r"\text{坏}")
        self.check(a, b)
        for x, y in (("坏", "好"), ("vb", "bv"), (">", "<")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))


class CoboundaryExpansion(unittest.TestCase):
    @staticmethod
    def check(a, b):
        from structure import thin_tree_paper, coboundary_words
        thin_tree_paper("sample.tex", a, b, coboundary_words)

    def test_edge_zero(self):
        a = r"\[kt,\ \text{if that path lies in $J$ and uses edge $0$}.\]"
        b = r"\[kt,\ \text{若该路径位于 $J$ 中且经过边 $0$}.\]"
        self.check(a, b)
        for x, y in (("经过", "不经过"), ("kt", "k"), ("J", "D")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_homology(self):
        a = r"\[H_j(G)\to H_j(G')\quad\text{is a pro-isomorphism for }a\ge2j+r-1.\]"
        b = a.replace("is a pro-isomorphism for ", " 是 pro-同构，当 ")
        self.check(a, b)
        for x, y in (("pro-", ""), ("ge", "le"), ("+r", "-r")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_attachments(self):
        a = (r"\begin{tikzpicture}\node[old] (deletef) at (-3.3,-1.1) {A vertex of $F$ is deleted};"
             r"\draw[arrow] (survives.south west) -- (deletef.north east);\end{tikzpicture}")
        b = a.replace("A vertex of $F$ is deleted", "删去 $F$ 的一个顶点")
        self.check(a, b)
        for x, y in (("删去", "添入"), ("north", "south"), ("$F$", "$O$")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_coboundary(self):
        a = r"\[(\delta_i f)(\tau)=\sum_{\sigma\subset\tau}f(\sigma)\quad\text{in }\F.\]"
        b = a.replace(r"\text{in }\F", r"\text{在 }\F\text{ 中}")
        self.check(a, b)
        for x, y in (("在", "不在"), ("subset", "supset"), ("delta_i", "delta_j")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))


class DeterministicRamanujan(unittest.TestCase):
    @staticmethod
    def check(a, b):
        from structure import thin_tree_paper, ramanujan_words
        thin_tree_paper("sample.tex", a, b, ramanujan_words)

    def test_both_signs(self):
        a = r"\[a_w\quad\text{for every vertex $p$, both signs, and $2e\le w\le2d$}.\]"
        b = r"\[a_w\quad\text{对每个顶点 $p$、两种符号及 $2e\le w\le2d$}.\]"
        self.check(a, b)
        for x, y in (("每个", "某个"), ("两种", "一种"), ("2e", "2d")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_strict_spectrum(self):
        a = r"\[-s<\lambda<s\quad\text{for every eigenvalue $\lambda$ of }A_G|_{\mathbf1^\perp}.\]"
        b = a.replace(r"for every eigenvalue $\lambda$ of ", r"对每个特征值 $\lambda$，所论算子为 ")
        self.check(a, b)
        for x, y in (("<s", r"\le s"), ("-s", "s"), ("perp", "top")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_switch(self):
        a = (r"\begin{tikzpicture}\node at (1,-.8) {\small Switched edges};"
             r"\draw[edge] (u2)--(y2);\draw[edge] (x2)--(v2);\end{tikzpicture}")
        b = a.replace("Switched edges", "换边后的边")
        self.check(a, b)
        for x, y in (("换边后的边", "原来的边"), ("u2", "v2"), ("x2", "y2")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_moments(self):
        a = r"\[\text{retained factors}\quad\text{absolute first moment}\quad\text{second moment}\]"
        b = r"\[\text{保留的因子}\quad\text{一阶绝对矩}\quad\text{二阶矩}\]"
        self.check(a, b)
        for x, y in (("保留", "删去"), ("绝对", ""), ("二阶", "三阶")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))


class BSDElliptic(unittest.TestCase):
    def test_heading_space(self):
        from bsd_elliptic import HEADING_SPACE, check_heading_space
        other = r"\newcommand{\Q}{\mathbb Q}"
        self.assertEqual(check_heading_space(HEADING_SPACE + other), other)
        for changed in ("", HEADING_SPACE * 2, HEADING_SPACE.replace("24", "20"),
                        HEADING_SPACE.replace(r"\Needspace", r"\setcounter{section}")):
            with self.assertRaises(ValueError):
                check_heading_space(changed)

    def test_tree_node_syntax(self):
        from structure import math_only_tree
        label = (r"$*$} child {node {$0\to1$} child {node[last] {$3\to4$}}"
                 r" child {node {$7\to0$}}")
        self.assertTrue(math_only_tree(label))
        for x in (label.replace("3", "3$ unverified $"), label.replace("node ", "note "),
                  label + " text", "child", "$a$} child {node {entry}}"):
            self.assertFalse(math_only_tree(x))

    def test_proof_links(self):
        from bsd_elliptic import event_rows
        en = r"Use the \hyperref[proof:x]{proof of \Cref*{thm:t}} in \S\ref{sect:1}."
        zh = r"利用\hyperref[proof:x]{\Cref*{thm:t}的证明}，见 \S\ref{sect:1}。"
        self.assertEqual(event_rows(en), event_rows(zh))
        for old, new in (("Cref*", "Cref"), ("thm:t", "thm:s"), ("proof:x", "proof:y"),
                         ("sect:1", "sect:10")):
            self.assertNotEqual(event_rows(en), event_rows(zh.replace(old, new)))

    def test_companion_arguments(self):
        from bsd_elliptic import event_rows
        for name in ("inConstruction", "inComparison", "inPeriods"):
            src = "\\" + name + "{theorem}{1.1}"
            self.assertNotEqual(event_rows(src), event_rows(src.replace("1.1", "1.2")))
            self.assertNotEqual(event_rows(src), event_rows(src.replace("theorem", "lemma")))

    def test_prescribed_splitting_order(self):
        from bsd_elliptic import translate_markers
        original = "\\cite[main theorem,\n(ii) and (i)]{BFH}"
        self.assertEqual(translate_markers(original), r"\cite[主定理第~(ii) 和 (i) 项]{BFH}")
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            translate_markers(original.replace("(ii)", "(iv)"))

    def test_counts_table_and_plot(self):
        from bsd_elliptic import translate_markers, event_rows, figure_tokens
        a = (r"\[\text{Primes counted}\qquad \text{None}&4&4&12&2.811\]"
             r"\begin{tikzpicture}\node {input};\end{tikzpicture}")
        b = a.replace("Primes counted", "已计点的素数").replace("None", "无").replace("input", "输入")
        self.assertEqual(event_rows(translate_markers(a)), event_rows(b))
        self.assertNotEqual(event_rows(translate_markers(a)), event_rows(b.replace("12", "13")))
        self.assertNotEqual(figure_tokens(translate_markers(a)), figure_tokens(b.replace("输入", "输出")))

    def test_bibliography_math(self):
        from bsd_elliptic import verify_titles
        a = b = "\\begin{thebibliography}{BSD}\n"
        for i in range(118):
            item = rf"\bibitem{{k{i}}} A. \emph{{A value of $L$}}, in \emph{{Volume $I$}}." + "\n"
            a += item
            b += item + "译名《$L$ 的一个值》。载于《卷 $I$》。\n"
        self.assertEqual(verify_titles(a, b).count("译名《"), 118)
        for x, y in (("载于《卷 $I$》。", ""), ("卷 $I$", "卷 $II$"), ("A.", "B.")):
            with self.assertRaises(ValueError):
                verify_titles(a, b.replace(x, y, 1))

    def test_index_targets(self):
        from bsd_elliptic import index_targets
        s = (r"\label{x}\label{y}\begin{multicols}{2}"
             + r"\ixpage{x}" * 75 + r"\ixpair{x}{y}" * 36 + r"\end{multicols}")
        self.assertEqual(index_targets(s), {"x", "y"})
        for text in (s.replace("ixpage{x}", "ixpage{z}", 1), s.replace(r"\ixpair{x}{y}", "", 1)):
            with self.assertRaises(ValueError):
                index_targets(text)


class BSDEquivariant(unittest.TestCase):
    def test_equation_and_component(self):
        from bsd_equivariant import event_rows
        src = r"\part{Title}\begin{lemma}$\chi\ne1$\eqref{t}\end{lemma}\par\introProofTag"
        good = src.replace("Title", "题名")
        self.assertEqual(event_rows(src), event_rows(good))
        for x, y in (("chi", "psi"), ("ne1", "ne0"), ("{t}", "{u}"), ("lemma", "remark"),
                     ("part", "section"), ("introProofTag", "relax")):
            self.assertNotEqual(event_rows(src), event_rows(good.replace(x, y)))

    def test_companion_and_drawing(self):
        from bsd_equivariant import figure_tokens, translate_markers
        a = r"\begin{tikzpicture}" + "\n\n" + r"\node[right,black] {Curve};\end{tikzpicture}"
        zh = translate_markers(a)
        self.assertIn("曲线", zh)
        self.assertNotEqual(figure_tokens(zh), figure_tokens(zh.replace("right", "left")))
        self.assertEqual(translate_markers(r"\cite[Conjecture~1.1]{I}"), r"\cite[猜想~1.1]{I}")
        with self.assertRaises(ValueError):
            translate_markers(r"\cite[Theorem~\inBSD{theorem}{999.99}]{VII}")

    def test_index_and_macro(self):
        from bsd_equivariant import check_index, index_targets
        src = (r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
               r"\label{x}\label{y}\begin{multicols}{2}\ixhead{A}"
               + r"\ixterm{Name}{\ixpage{x}}" * 292 + r"\ixsubterm{Pair}{\ixpair{x}{y}}" * 40
               + r"\end{multicols}")
        self.assertEqual(index_targets(src), {"x", "y"})
        zh = src.replace("Name", "题名").replace("Pair", "一对")
        check_index(src, zh)
        for x, y in (("ixpair{x}{y}", "ixpair{y}{x}"), ("ixterm{", "ixsubterm{"),
                     ("pageref*", "pageref")):
            with self.assertRaises(ValueError):
                check_index(src, zh.replace(x, y, 1))
        for x in (zh.replace("ixpage{x}", "ixpage{z}", 1), zh.replace(r"\ixpair{x}{y}", "", 1)):
            with self.assertRaises(ValueError):
                index_targets(x)

    def test_two_titles(self):
        from bsd_equivariant import verify_titles
        en = zh = "\\begin{thebibliography}{BSD}\n"
        for i in range(231):
            row = rf"\bibitem{{K{i}}} A, \emph{{Title}}, in \emph{{Value of $L$}}." + "\n"
            en += row
            zh += row + "译名《标题》。载于《$L$ 的值》。\n"
        self.assertEqual(verify_titles(en, zh).count("译名《标题》。"), 231)
        for old, new in (("载于《$L$ 的值》。", ""), ("$L$ 的值", "$M$ 的值"),
                         ("标题", "Title"), ("K0", "K2"), ("A,", "B,")):
            with self.assertRaises(ValueError):
                verify_titles(en, zh.replace(old, new, 1))


class BSDNumberFields(unittest.TestCase):
    def test_event_order(self):
        from bsd_number_fields import event_rows
        en = r"At $v$, \Cref{thm:bsd} gives $\#\Sha(A/K)$.\footnote{See \cite{BSDI}.}"
        zh = r"在 $v$ 处，\Cref{thm:bsd}给出 $\#\Sha(A/K)$。\footnote{见\cite{BSDI}。}"
        self.assertEqual(event_rows(en), event_rows(zh))
        for x, y in ((r"\#", ""), ("thm:bsd", "th:rg"), ("footnote", "emph"), ("BSDI", "BSDII")):
            self.assertNotEqual(event_rows(en), event_rows(zh.replace(x, y)))
        self.assertNotEqual(event_rows(r"\Crefrange{a}{b}"), event_rows(r"\Crefrange{b}{a}"))

    def test_cover_and_multiplicity(self):
        from bsd_number_fields import event_rows
        x = r"\stepcounter{equation}\begin{equation}\prod_v f(v)\end{equation}"
        for a, b in (("stepcounter", "refstepcounter"), ("prod", "sum"), ("{equation}", "{theorem}")):
            self.assertNotEqual(event_rows(x), event_rows(x.replace(a, b, 1)))

    def test_two_panel_drawing(self):
        from bsd_number_fields import figure_tokens
        pair = "\\begin{tikzpicture}\n\\draw (0,0)--(1,0);\n\n\\node at (7,3) {图};\n\\end{tikzpicture}"
        self.assertNotEqual(figure_tokens(pair), figure_tokens(pair.replace("7,3", "7,4")))
        self.assertNotEqual(figure_tokens(pair), figure_tokens(pair.replace("图", "轴")))

    def test_chinese_conditions(self):
        from bsd_number_fields import translate_markers
        self.assertEqual(translate_markers(r"\text{for rows of the first group}"),
                         r"\text{对第一组中的行}")
        self.assertEqual(translate_markers(r"\cite[Theorem~\inArtin{thm}{1.1}]{ArtinI}"),
                         r"\cite[定理~\inArtin{thm}{1.1}]{ArtinI}")
        with self.assertRaises(ValueError):
            translate_markers(r"\cite[Theorem~\inArtin{thm}{1.8}]{ArtinI}")


class ArtinInterpolation(unittest.TestCase):
    def test_order(self):
        from artin_interpolation import event_rows
        en = r"At $i\gamma$ through $m-1$, see \ref{jets}."
        good = r"在 $i\gamma$ 处直至 $m-1$ 阶，见 \ref{jets}。"
        self.assertEqual(event_rows(en), event_rows(good))
        for x, y in (("m-1", "m"), ("gamma", "delta"), ("jets", "padding")):
            self.assertNotEqual(event_rows(en), event_rows(good.replace(x, y)))
        self.assertNotEqual(event_rows(en), event_rows(r"$i\gamma$ \ref{jets} $m-1$"))

    def test_predicate(self):
        from artin_interpolation import event_rows, translate_markers
        x = translate_markers(r"\[ \text{for each }L\ge1 \]")
        self.assertEqual(x, r"\[ \text{对每个 }L\ge1 \]")
        self.assertNotEqual(event_rows(x), event_rows(x.replace("每个", "某个")))
        self.assertNotEqual(event_rows(x), event_rows(x.replace("ge", "le")))

    def test_locator(self):
        from artin_interpolation import translate_markers
        self.assertEqual(translate_markers(r"\cite[Theorem~3.5(2)]{X}"),
                         r"\cite[定理~3.5(2)]{X}")
        with self.assertRaises(ValueError):
            translate_markers(r"\cite[Theorem~3.5(3)]{X}")


class MonotoneGraph(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import monotone_graph_paper, monotone_graph_words
        b = monotone_graph_words(a)
        monotone_graph_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                monotone_graph_paper("test", a, b.replace(x, y))

    def test_fixed(self):
        self.check_parts(r"\begin{picture}(460,190)\put(430,146){\makebox(28,20){\shortstack{"
                         r"\scriptsize fixed\\[-1pt]\scriptsize by $y$}}}\end{picture}",
                         [("固定", "自由"), ("430", "431"), ("$y$", "$x$")])

    def test_support(self):
        self.check_parts(r"\[|S\cap F_B|=d_S(u)=2.\]",
                         [("cap", "cup"), ("u", "v"), ("2", "1")])

    def test_threshold(self):
        self.check_parts(r"$C\log(1/(2\varepsilon))/(\log n)^2$",
                         [("2\\varepsilon", "\\varepsilon"), ("^2", "")])

    def test_edition(self):
        self.check_parts(r"\cite[arXiv version~2, Section~7.4]{K}",
                         [("第~2", "第~1"), ("7.4", "7.3")])


class Influence(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import influence_paper, influence_words
        b = influence_words(a)
        influence_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                influence_paper("test", a, b.replace(x, y))

    def test_threshold_exponent(self):
        self.check_parts(r"$\Var_p(f)\le C_r I_p(f)/(\log n)^{r/(r-1)}$",
                         [("r-1", "r+1"), ("C_r", "C_n"), (r"\le", r"\ge")])

    def test_parameters(self):
        self.check_parts(r"\[\sigma=\sqrt{p(1-p)}\qquad x_{e\leftarrow b}\]",
                         [("p(1-p)", "1-p"), ("leftarrow", "rightarrow")])

    def test_support(self):
        self.check_parts(r"\[\sum_{S\ne\varnothing}|S|\widehat f(S)^2=\sigma^2 I_p(f).\]",
                         [("|S|", ""), ("^2", ""), ("ne", "in")])

    def test_location(self):
        self.check_parts(r"\cite[Section~5, p.~2999]{FK96}\cite[Lemma~3.1 and Proposition~3.2]{A}",
                         [("2999", "2993"), ("命题", "推论"), ("FK96", "FK")])

    def test_formula_in_title(self):
        from structure import influence_paper
        a = r"\bibitem{B} $L^p(G)$"
        b = a + "\n" + r"译名《$L^p(G)$ 函数》。"
        influence_paper("references.tex", a, b)
        with self.assertRaises(ValueError):
            influence_paper("references.tex", a, b.replace("^p(G)$ 函数", "^2(G)$ 函数"))


class MatroidCounterexample(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import matroid_counterexample_paper, matroid_counterexample_words
        b = matroid_counterexample_words(a)
        matroid_counterexample_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                matroid_counterexample_paper("test", a, b.replace(x, y))

    def test_independence(self):
        self.check_parts(r"\[I_0\cup I_1\ne E\quad\text{for every independent }I_0\text{ in }M_0"
                         r"\text{ and independent }I_1\text{ in }M_1.\]",
                         [("任意", "某个"), ("M_1", "M_0"), (r"\ne ", "=")])

    def test_closure(self):
        self.check_parts(r"\[\text{there is an independent }I\subseteq X"
                         r"\text{ with }I\cup\{e\}\text{ dependent}\]",
                         [("存在", "任意"), ("相关", "独立"), (r"\cup", r"\cap")])

    def test_filter(self):
        self.check_parts(r"\[u,y\notin\mathcal U\qquad\text{and }\rho(D\setminus u)>\rho(D\setminus y)\]",
                         [("且", "或"), (">", "<"), ("notin", "in")])

    def test_trichotomy(self):
        self.check_parts(r"\[I\text{ is Upper}\qquad Y\text{ is Lower}\]",
                         [("上区", "下区"), ("下区", "上区")])

    def test_equivalence(self):
        self.check_parts(r"\[(M,N)\text{ satisfies intersection}\Longleftrightarrow"
                         r"(M,N^*)\text{ has a packing/covering partition}\]",
                         [("^*", ""), ("相交", "覆盖"), ("Longleftrightarrow", "Longrightarrow")])

    def test_paths(self):
        self.check_parts(r"\begin{tikzpicture}\draw[->] (1,1)--(4,1) node[midway,above] {outward};"
                         r"\node at (0,0) {central bundle};\end{tikzpicture}",
                         [("向外", "向内"), ("中央", "左侧"), ("->", "<-")])

    def test_references(self):
        self.check_parts(r"\cite[Theorem~1.4 and Question~1.5]{J}",
                         [("问题", "定理"), ("1.5", "1.4")])

    def test_axiom(self):
        self.check_parts(r"\begin{description}\item[(IM)] $I\subseteq X$\end{description}",
                         [("(IM)", "(I3)"), (r"\subseteq", r"\supseteq")])


class IndependentSet(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import independent_set_paper, independent_set_words
        b = independent_set_words(a)
        independent_set_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                independent_set_paper("test", a, b.replace(x, y))

    def test_quantifier(self):
        self.check_parts(r"\[c_s\log d/d\qquad\text{for each fixed }s\ge5.\]",
                         [("每个", "某个"), (r"\ge", r"\le"), ("c_s", "c_r")])

    def test_triangle(self):
        self.check_parts(r"\[\mu(u,v,z)\qquad\hbox{for each ordered triangle $(u,v,z)$}\]",
                         [("有序", "无序"), ("(u,v,z)$", "(u,z,v)$")])

    def test_admissible(self):
        self.check_parts(r"\[Y_{u,v}=y\text{ and }K_u(y,v)\ge w_v e^{-\sqrt x}\]",
                         [("且", "或"), ("y,v", "v,y"), ("-", "+")])

    def test_split(self):
        self.check_parts(r"\begin{tikzpicture}\node at (1,0) {Before splitting};"
                         r"\node at (2,0) {label $y$ at $u$};\end{tikzpicture}",
                         [("前", "后"), ("1,", "0,"), ("$y$", "$z$")])

    def test_tikz_key(self):
        from structure import tikz_prose
        s = r"\node[align=center,inner sep=0pt] at (0,1) {inner sep=0pt};"
        self.assertEqual(tikz_prose(s), s.replace("inner sep", "inner-sep", 1))

    def test_location(self):
        self.check_parts(r"\cite[Theorem~30 and Corollary~31]{B}",
                         [("31", "30"), ("推论", "引理")])

    def test_formula(self):
        self.check_parts(r"\[\ell:=\log\frac{w_v}{K_u(y,v)}\quad\text{satisfies}\quad"
                         r"\mathbb E\ell=H_j\le A_C\log x.\]",
                         [("满足", "不满足"), ("w_v", "w_u"), ("H_j", "H_i")])


class Correspondence(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import correspondence_paper, correspondence_words
        b = correspondence_words(a)
        correspondence_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                correspondence_paper("test", a, b.replace(x, y))

    def test_prices(self):
        self.check_parts(r"\[w_i x_i/b,\ i\text{ high},\quad w_i,\ i\text{ low or middle}\]",
                         [("高价", "低价"), ("或", "且"), ("x_i/b", "x_i")])

    def test_triangles(self):
        self.check_parts(r"\[\sum_{\{a,u,v\}\text{ a triangle of }F'}q_aq_uq_v\]",
                         [("三角形", "边"), ("F'", "F"), ("q_v", "q_z")])

    def test_incidence(self):
        self.check_parts(r"\[\PP((u,v)\text{ is not qualified})\le\frac{X}{Y}\]",
                         [("不合格", "合格"), (r"\le", r"\ge"), ("u,v", "v,u")])

    def test_matching(self):
        self.check_parts(r"\[\text{some size-$m$ matching in $\mathcal E_v$}"
                         r"\\\text{has all endpoints activating}\]",
                         [("所有端点", "一个端点"), ("$m$", "$n$"), ("E_v", "E_u")])

    def test_copies(self):
        self.check_parts(r"\begin{tikzpicture}\node at (0,1) {each copy retains weight $q_u$};"
                         r"\end{tikzpicture}",
                         [("副本", "顶点"), ("1)", "0)"), ("q_u", "q_v")])

    def test_locators(self):
        self.check_parts(r"\cite[Sections~2 and~6--8]{A}", [("6--8", "6--9"), ("2", "3")])

    def test_bibliography(self):
        from structure import correspondence_paper
        r = r"\bibitem{k} A theorem on $K_r$."
        b = r + "\n译名《关于 $K_r$ 的一个定理》。"
        correspondence_paper("references.tex", r, b)
        for bad in (b.replace("K_r", "K_s"), b.replace("theorem", "bound"), b[:-2]):
            with self.assertRaises(ValueError):
                correspondence_paper("references.tex", r, bad)

    def test_macro(self):
        from structure import correspondence_paper
        with self.assertRaises(ValueError):
            correspondence_paper("preamble.tex", r"\newcommand{\KL}{a}", r"\newcommand{\KL}{b}")


class Halving(unittest.TestCase):
    def check_parts(self, a, edits):
        from structure import halving_paper, halving_words
        b = halving_words(a)
        halving_paper("test", a, b)
        for x, y in edits:
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                halving_paper("test", a, b.replace(x, y))

    def test_flux(self):
        self.check_parts(r"\[a=\text{token exits from }B-\text{token entries into }B\]",
                         [("离开", "进入"), ("进入", "离开"), ("}-", "}+"), ("筹码数", "点数")])

    def test_directions(self):
        self.check_parts(r"\[v\le0\quad\text{if $C\subset K$ lies strictly after $t$}\]",
                         [("之后", "之前"), ("严格", ""), (r"\le", r"\ge"), ("$t$", "$s$")])

    def test_rank_table(self):
        self.check_parts(r"\begin{tabular}{lll}Vertex & $N^{-1}$ & $\mu$ on $Z$\end{tabular}",
                         [("顶点", "边"), ("&", ""), ("N", "M"), (r"\mu", r"\nu")])

    def test_labels(self):
        self.check_parts(r"\begin{tikzpicture}\node at (0,1) {\textbullet\ Initial pair $0,v_1$};"
                         r"\end{tikzpicture}",
                         [("初始", "终止"), ("1)", "0)"), ("v_1", "v_2")])

    def test_pages(self):
        self.check_parts(r"\cite[Lemma~3.2 and the following reduction, pp.~10--11]{L}",
                         [("3.2", "3.3"), ("10--11", "10"), ("归约", "")])


class SquareFree(unittest.TestCase):
    def test_predicate(self):
        from structure import squarediff_paper, squarediff_words
        a = r"\[A\text{ is square-difference-free},\ p\text{ odd prime},\ q\ \mathrm{squarefree}.\]"
        b = squarediff_words(a)
        squarediff_paper("test", a, b)
        for x, y in (("无平方差", "有平方差"), ("奇素数", "奇数"), ("无平方因子", "素数")):
            with self.assertRaises(ValueError):
                squarediff_paper("test", a, b.replace(x, y))

    def test_prime(self):
        from structure import squarediff_paper, squarediff_words
        a = r"\[ p\ {\rm prime},\ \eta\ {\rm on}\ X_B,\ A'\ {\rm square\text{-}difference\text{-}free}. \]"
        b = squarediff_words(a)
        squarediff_paper("test", a, b)
        for x, y in (("为素数", "为奇数"), ("在", "不在"), ("无平方差集", "有平方差集")):
            self.assertIn(x, b)
            with self.assertRaises(ValueError):
                squarediff_paper("test", a, b.replace(x, y))

    def test_diagram(self):
        from structure import squarediff_paper, squarediff_words
        a = r"\begin{tikzpicture}\node at (0,1) {Graph mixing\\Section~\ref{g}};\end{tikzpicture}"
        b = squarediff_words(a)
        self.assertIn("图的混合性", b)
        squarediff_paper("test", a, b)
        for x, y in (("0,1", "1,0"), ("{g}", "{x}"), ("混合性", "连通性")):
            with self.assertRaises(ValueError):
                squarediff_paper("test", a, b.replace(x, y))

    def test_row(self):
        from structure import squarediff_paper
        a = r"\begin{tabular}{ll}$Q$&Scale\\$H$&Limit\\\end{tabular}"
        b = a.replace("Scale", "尺度").replace("Limit", "界")
        name = "figures/parameter-roles.tex"
        squarediff_paper(name, a, b)
        for x, y in (("&尺度", "尺度"), (r"\\$H$", r"$H$\\"), ("$Q$", "$q$")):
            with self.assertRaises(ValueError):
                squarediff_paper(name, a, b.replace(x, y))

    def test_uniform_moments(self):
        from structure import squarediff_paper, squarediff_words
        a = r"\begin{tikzpicture}\node at (0,1) {Uniform lift moments\\Section~\ref{m}};\end{tikzpicture}"
        b = squarediff_words(a)
        self.assertIn("提升的一致矩估计", b)
        squarediff_paper("test", a, b)
        with self.assertRaises(ValueError):
            squarediff_paper("test", a, b.replace("一致矩估计", "一阶矩估计"))

    def test_locator(self):
        from structure import squarediff_paper, squarediff_words
        a = r"\cite[Lemma~3.6 and the proof of Theorem~3.7]{a},\cite[Section~4 of the arXiv version]{b}"
        b = squarediff_words(a)
        squarediff_paper("test", a, b)
        for x, y in (("3.7", "3.6"), ("证明", "推论"), ("arXiv 版", ""), ("{b}", "{a}")):
            with self.assertRaises(ValueError):
                squarediff_paper("test", a, b.replace(x, y))


class PrimeDifferences(unittest.TestCase):
    def test_unit_root(self):
        from structure import prime_difference_paper, prime_difference_words
        a = r"\[p\nmid T_l(x)\qquad\text{and}\qquad F'(x)\ne0\pmod p.\]"
        b = prime_difference_words(a)
        prime_difference_paper("test", a, b)
        for x, y in (("且", "或"), ("nmid", "mid"), ("F'", "F"), ("ne0", "ne1")):
            with self.assertRaises(ValueError):
                prime_difference_paper("test", a, b.replace(x, y))

    def test_index(self):
        from structure import prime_difference_paper, prime_difference_words
        a = r"\begin{tikzpicture}\node at (0,1) {sublist $a$};\end{tikzpicture}"
        b = prime_difference_words(a)
        self.assertIn("子列表", b)
        prime_difference_paper("test", a, b)
        for x, y in (("0,1", "1,0"), ("$a$", "$1$"), ("子列表", "原列表")):
            with self.assertRaises(ValueError):
                prime_difference_paper("test", a, b.replace(x, y))

    def test_prime_powers(self):
        from structure import prime_difference_paper, prime_difference_words
        a = r"\[\Lambda'(n)=(\log n)\mathbf 1_{\{n\text{ is prime}\}}.\]"
        b = prime_difference_words(a)
        prime_difference_paper("test", a, b)
        for x, y in (("Lambda'", "Lambda"), ("素数", "素数幂"), ("log", "exp")):
            with self.assertRaises(ValueError):
                prime_difference_paper("test", a, b.replace(x, y))

    def test_locator(self):
        from structure import prime_difference_paper, prime_difference_words
        a = r"\cite[Theorem~1.1 and the following remarks]{ref}, $\text{from Proposition~\ref{prop:prime-minor-arcs}}$."
        b = prime_difference_words(a)
        prime_difference_paper("test", a, b)
        for x, y in (("其后", "其前"), ("1.1", "1.2"), ("minor", "major"), ("命题", "定理")):
            with self.assertRaises(ValueError):
                prime_difference_paper("test", a, b.replace(x, y))


class Intersective(unittest.TestCase):
    def test_predicate(self):
        from structure import intersective_paper, intersective_words
        a = r"\[\sum_{p\text{ prime}}p^{-1}\quad\hbox{in at least $t+1$ blocks }b\notin S.\]"
        b = intersective_words(a)
        intersective_paper("test", a, b)
        p = r"\[p\ \mathrm{prime} \quad u\le H\ \mathrm{squarefree}\]"
        zp = r"\[p\ \text{为素数} \quad u\le H\ \text{无平方因子}\]"
        self.assertEqual(intersective_words(p), zp)
        intersective_paper("test", p, zp)
        for x, y in (("无平方", "有平方"), ("为素数", "为合数")):
            with self.assertRaises(ValueError):
                intersective_paper("test", p, zp.replace(x, y))
        for x, y in (("至少", "至多"), ("t+1", "t-1"), ("素数", "合数"), (r"\notin", r"\in")):
            with self.assertRaises(ValueError):
                intersective_paper("test", a, b.replace(x, y))

    def test_diagram(self):
        from structure import intersective_paper, intersective_words
        a = r"\begin{tikzpicture}\node at (0,1) {probability $1/r_*$};\end{tikzpicture}"
        b = intersective_words(a)
        self.assertIn("概率", b)
        intersective_paper("test", a, b)
        for x, y in (("0,1", "1,0"), ("1/r_*", "r_*"), ("概率", "权重")):
            with self.assertRaises(ValueError):
                intersective_paper("test", a, b.replace(x, y))

    def test_abstract(self):
        from structure import intersective_paper
        a = r"\begin{abstract}Exponent $c_k>0$ for $k\ge2$.\end{abstract}"
        b = a.replace("Exponent", "指数").replace("for", "适用于")
        intersective_paper("main.tex", a, b)
        for x, y in (("c_k", "c_h"), (">", "<"), (r"\ge", ">")):
            with self.assertRaises(ValueError):
                intersective_paper("main.tex", a, b.replace(x, y))

    def test_locator(self):
        from structure import intersective_paper, intersective_words
        a = r"See \cite[Sections~2.4--2.5 and~4 of the revised version]{Rice2019}, Eq.~\eqref{a}."
        b = intersective_words(a)
        intersective_paper("test", a, b)
        self.assertEqual(
            intersective_words(r"\cite[Theorem~2.8 of the arXiv version]{Hatami2010}"),
            r"\cite[arXiv 版定理~2.8]{Hatami2010}")
        self.assertEqual(
            intersective_words(r"\cite[Proposition~4.1 and Lemmas~4.2--4.3]{squarepower}"),
            r"\cite[命题~4.1 和引理~4.2--4.3]{squarepower}")
        for x, y in (("修订版", ""), ("2.5", "2.6"), ("{a}", "{b}"), ("2019", "2018")):
            with self.assertRaises(ValueError):
                intersective_paper("test", a, b.replace(x, y))


class CycleEdge(unittest.TestCase):
    def test_expansion(self):
        from structure import cycle_edge_paper
        a = r"\[P[V']\text{ has cut expansion at least }\tau=D^{0.74}.\]"
        b = r"\[P[V']\text{ 的割扩张率至少为 }\tau=D^{0.74}.\]"
        cycle_edge_paper("test", a, b)
        for x, y in (("至少", "至多"), ("0.74", "0.47"), ("V'", "V")):
            with self.assertRaises(ValueError):
                cycle_edge_paper("test", a, b.replace(x, y))

    def test_introduction(self):
        from structure import cycle_edge_paper
        a = (r"\begin{abstract}\(n\)\end{abstract}\section{First}\Cref{thm:main}"
             r"\cite[Theorems~1.3 and~1.4]{BM2024}\input{sections/preliminaries}")
        b = a.replace("First", "引言").replace("Theorems~1.3 and~1.4", "定理~1.3 和~1.4")
        cycle_edge_paper("main.tex", a, b)
        for x, y in (("thm:main", "lem:main"), ("1.4", "1.9"), ("定理", "引理"), ("(n", "(m")):
            with self.assertRaises(ValueError):
                cycle_edge_paper("main.tex", a, b.replace(x, y))

    def test_pair_probability(self):
        from structure import cycle_edge_paper
        a = r"\[\Pr(\{u,v\}\text{ is a pair})=\dfrac1{m-1}\quad m\text{ even}.\]"
        b = a.replace(" is a pair", " 配成一对").replace(" even", " 为偶数")
        cycle_edge_paper("sample", a, b)
        for x, y in (("偶", "奇"), ("m-1", "m+1"), ("配成", "没有配成")):
            with self.assertRaises(ValueError):
                cycle_edge_paper("sample", a, b.replace(x, y))

    def test_demand_load(self):
        from structure import cycle_edge_paper
        a = r"\[\text{number of demand-end occurrences at }x \le d_{F(Y)}(x)\le a.\]"
        b = r"\[x\text{ 作为需求端点出现的次数} \le d_{F(Y)}(x)\le a.\]"
        cycle_edge_paper("test", a, b)
        for x, y in (("端点", "内部点"), ("(x)", "(y)"), (r"\le", r"\ge")):
            with self.assertRaises(ValueError):
                cycle_edge_paper("test", a, b.replace(x, y))


class PairedStates(unittest.TestCase):
    def test_citations(self):
        from structure import paired_paper
        a = r"\citet[Section~1]{HK2018} \cite[Section~3.2.1, Lemma~1]{Kenyon2014}"
        b = r"\citet[第~1 节]{HK2018} \cite[第~3.2.1 节引理~1]{Kenyon2014}"
        paired_paper("sample", a, b)
        for x, y in (("citet", "cite"), ("3.2.1", "3.1.2"), ("引理", "定理")):
            with self.assertRaises(ValueError):
                paired_paper("sample", a, b.replace(x, y))

    def test_exponential_sum(self):
        from structure import paired_paper
        a = r"\[Z(x)=\sum_{(r,s)\ {\rm pair}}\ii^{J(r,s)}\exp(x\omega(s)).\]"
        b = a.replace(r"{\rm pair}", r"\text{为配对}")
        paired_paper("sample", a, b)
        for x, y in (("配对", "状态"), ("J(r,s)", "J(s,r)"), ("omega(s)", "omega(r)")):
            with self.assertRaises(ValueError):
                paired_paper("sample", a, b.replace(x, y))

    def test_end_of_proof(self):
        from structure import paired_paper
        a = r"\begin{abstract}\(3\)\end{abstract}\section{A}\begin{proof}\(A\ne B\)\end{proof}"
        b = a.replace("{A}", "{引言}")
        paired_paper("paper.tex", a, b)
        for x, y in (("3", "2"), (r"\ne", "=")):
            with self.assertRaises(ValueError):
                paired_paper("paper.tex", a, b.replace(x, y))

    def test_triangle(self):
        from structure import paired_paper
        a = (r"\begin{tikzpicture}\draw[->] (v)--(w);"
             r"\node at (0,0) {The local spoke detour};\end{tikzpicture}")
        b = a.replace("The local spoke detour", "局部改走辐条的路径")
        paired_paper("triangle-figure.tex", a, b)
        for x, y in (("(v)--(w)", "(w)--(v)"), ("->", "<-"), ("辐条", "弦")):
            with self.assertRaises(ValueError):
                paired_paper("triangle-figure.tex", a, b.replace(x, y))


class CirculantHadamard(unittest.TestCase):
    def test_odd(self):
        from structure import circulant_paper
        a = r"\[n=2^{2s}u^2,\quad u>0\ \text{odd}.\]"
        b = a.replace("odd", "为奇数")
        circulant_paper("sample.tex", a, b)
        for x, y in (("奇", "偶"), ("2s", "s"), (">", "<")):
            with self.assertRaises(ValueError):
                circulant_paper("sample.tex", a, b.replace(x, y))

    def test_locators(self):
        from structure import circulant_paper
        a = "\\cite[Lemma~6 through Theorem~8 and its Corollary,\npp.~334--336]{Turyn1965}"
        b = r"\cite[第~334--336 页引理~6 至定理~8 及其推论]{Turyn1965}"
        circulant_paper("sample.tex", a, b)
        for x, y in (("推论", "猜想"), ("336", "337"), ("定理~8", "定理~9")):
            with self.assertRaises(ValueError):
                circulant_paper("sample.tex", a, b.replace(x, y))

    def test_barker(self):
        from structure import circulant_paper
        a = r"\[\begin{array}{c|l}7 & \texttt{+++{-}{-}+{-}}\end{array}\]"
        circulant_paper("sample.tex", a, a)
        for x, y in (("{-}", "+"), ("+++", "++"), ("7", "6")):
            with self.assertRaises(ValueError):
                circulant_paper("sample.tex", a, a.replace(x, y))

    def test_enumeration(self):
        from structure import circulant_paper
        a = r"\begin{enumerate}[label=\textup{(\roman*)}]\item \(p\)\end{enumerate}"
        with self.assertRaises(ValueError):
            circulant_paper("sample.tex", a, a.replace("roman", "arabic"))


class SelectorThreshold(unittest.TestCase):
    @staticmethod
    def check(a, b, name="sections/selector.tex"):
        from structure import selector_threshold_paper
        selector_threshold_paper(name, a, b)

    def test_probe_probability(self):
        a = r"Then $\P(a\text{ is bad})\le 1/10$."
        b = r"于是 $\P(a\text{ 是坏染色})\le 1/10$。"
        self.check(a, b)
        for x, y in (("坏", "好"), ("le", "ge"), ("10", "11")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_delay(self):
        f = "figures/one-level-delay.tex"
        a = (r"\begin{tikzpicture}\draw[->] (3,0) -- node[below]{delay one level} (4,0);"
             r"\node at (2,1) {inside $A_i$};\end{tikzpicture}")
        b = a.replace("delay one level", r"推迟\;一级").replace("inside $A_i$", "在 $A_i$ 内")
        self.check(a, b, f)
        for x, y in (("内", "外"), ("4,0", "2,0"), ("->", "<-"), ("一级", "两级")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y), f)

    def test_preprint(self):
        a = r"See \cite[arXiv version~1, Theorem~1.2]{Pham2024}."
        b = r"见文献~\cite[arXiv 第~1 版定理~1.2]{Pham2024}。"
        self.check(a, b)
        for x, y in (("第~1", "第~2"), ("1.2", "1.1"), ("2024", "2026")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))

    def test_threshold(self):
        a = r"\[q=\max\{p:\F\text{ is }p\text{-small}\}.\]"
        b = r"\[q=\max\{p:\F\text{ 是 }p\text{-小的}\}.\]"
        self.check(a, b)
        for x, y in (("小", "大"), ("max", "min"), ("p:", "q:")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(x, y))


class IntegralGraphThreshold(unittest.TestCase):
    def check(self, en, zh, changes):
        from structure import graph_threshold_paper
        prefix = "\\begin{abstract}A\\end{abstract}\n\n\\section{T}\n\n\\begin{proof}\n"
        suffix = "\n" + r"\end{proof}"
        graph_threshold_paper(prefix + en + suffix, prefix + zh + suffix)
        for before, after in changes:
            self.assertIn(before, zh)
            with self.assertRaises(ValueError):
                graph_threshold_paper(prefix + en + suffix, prefix + zh.replace(before, after) + suffix)

    def test_likelihood(self):
        self.check(r"\[\Prob(Z\text{ does not satisfy }\calQ)<1/2\]",
                   r"\[\Prob(Z\text{ 不满足 }\calQ)<1/2\]",
                   [("不满足", "满足"), ("<", ">"), ("1/2", "1/3")])

    def test_quantifier_and_copy(self):
        self.check(r"\[G\text{ contains a copy of }J\text{ for every }D_1,\ldots,D_k\]",
                   r"\[G\text{ 包含 }J\text{ 的一个副本}\text{ 对任意 }D_1,\ldots,D_k\]",
                   [("任意", "某个"), ("J", "H"), ("副本", "诱导副本")])

    def test_locator(self):
        self.check(r"Use \cite[Claim~3.9 and Section~6]{AHPT26}.",
                   r"见文献~\cite[断言~3.9 和第~6 节]{AHPT26}。",
                   [("3.9", "3.8"), ("第~6", "第~8"), ("AHPT26", "PP24")])

    def test_within_paragraph(self):
        self.check("A $x$ and $y$.\n\nB $z$.", "有 $x$ 和 $y$。\n\n另有 $z$。",
                   [("$x$ 和 $y$", "$y$ 和 $x$"), ("$y$。\n\n", "。\n\n$y$"), ("另有", r"\item")])


class ConstructiveThinTree(unittest.TestCase):
    @staticmethod
    def check(a, b):
        from structure import constructive_tree_words, thin_tree_paper
        thin_tree_paper("fig.tex", a, b, constructive_tree_words)

    def test_profile_metric(self):
        a = (r"\begin{tikzpicture}\node at (3,4) {move outward\\[2pt]length $R-\rho$};"
             r"\draw (point) -- (opposite);\end{tikzpicture}")
        b = a.replace("move outward", "向外移动").replace("length", "长度")
        self.check(a, b)
        for old, new in (("向外", "向内"), ("R-", "R+"), ("opposite", "center")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(old, new))

    def test_quantified_tree(self):
        a = r"\[v\le\ell(T)\ \text{for all spanning trees }T.\]"
        b = a.replace("for all spanning trees", "对所有生成树")
        self.check(a, b)
        for old, new in (("所有", "某棵"), ("le", "ge"), ("(T)", "(S)")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(old, new))

    def test_edition_locator(self):
        a = r"See \cite[author full manuscript, Definition~4.1 and Conjecture~6.1]{AsadpourEtAl2017}."
        b = r"见文献~\cite[作者完整版手稿，定义~4.1 和猜想~6.1]{AsadpourEtAl2017}。"
        self.check(a, b)
        for old, new in (("手稿", "摘要"), ("6.1", "6.2"), ("2017", "2010")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(old, new))

    def test_multiplicity(self):
        a = r"\[r/4\le r'\le r/2,\quad H'\text{ contains }r'\text{ disjoint spanning trees}\]"
        b = a.replace(" contains ", " 包含 ").replace(" disjoint spanning trees", " 棵边不交生成树")
        self.check(a, b)
        for old, new in (("边不交", "点不交"), ("r/4", "r/5"), ("H'", "H")):
            with self.assertRaises(ValueError):
                self.check(a, b.replace(old, new))


class StrongThinTree(unittest.TestCase):
    def test_derivative_comparison(self):
        from structure import thin_tree_paper as check
        a = r"\[\Phi_q^i(w)\leq\Phi_p^i(z)\qquad\text{for every }i.\]"
        b = r"\[\Phi_q^i(w)\leq\Phi_p^i(z)\qquad\text{对任意 }i.\]"
        check("mss.tex", a, b)
        for old, new in (("任意", "某个"), ("(w)", "(z)"), ("leq", "geq")):
            with self.assertRaises(ValueError):
                check("mss.tex", a, b.replace(old, new))

    def test_avoiding(self):
        from structure import thin_tree_paper as check
        a = r"\[C(B)=G\setminus \mathcal T[t_d(B)]\quad\text{if $B$ is avoiding}\]"
        b = a.replace("if $B$ is avoiding", "若 $B$ 为回避型")
        check("labels.tex", a, b)
        for old, new in (("为回避", "为非回避"), ("d(B)", "P(B)"), ("setminus", "cup")):
            with self.assertRaises(ValueError):
                check("labels.tex", a, b.replace(old, new))

    def test_hierarchy_transition(self):
        from structure import thin_tree_paper as check
        a = (r"\begin{tikzpicture}\node at (1,4) {parts of $\mathcal P_{i+1}$};"
             r"\draw (u) -- (v);\end{tikzpicture}")
        b = a.replace(r"parts of $\mathcal P_{i+1}$", r"$\mathcal P_{i+1}$ 的各部分")
        check("fig.tex", a, b)
        for old, new in (("各部分", "边"), ("i+1", "i"), ("(u)", "(w)")):
            with self.assertRaises(ValueError):
                check("fig.tex", a, b.replace(old, new))

    def test_reference_and_submodule(self):
        from structure import thin_tree_paper as check
        a = r"See \cite[Theorem~3.5, printed p.~22]{AOG}.\input{sections/hierarchy_bags}"
        b = r"见文献~\cite[定理~3.5，印刷版第~22 页]{AOG}。\input{sections/hierarchy_bags}"
        check("intro.tex", a, b)
        for old, new in (("22", "23"), ("3.5", "3.6"), ("_bags", "_compact")):
            with self.assertRaises(ValueError):
                check("intro.tex", a, b.replace(old, new))


class SecondNeighborhood(unittest.TestCase):
    def test_coverage(self):
        from structure import neighborhood_paper as check
        a = r"\[\{z\in Z:z\text{ is covered by no member of } \mathcal R'\cup\mathcal C'\}\]"
        b = r"\[\{z\in Z:z\text{ 不被 } \mathcal R'\cup\mathcal C'\text{ 中的任何成员覆盖}\}\]"
        check("prune.tex", a, b)
        for old, new in (("不被", "被"), ("任何", "所有"), ("C'", "C"), ("cup", "cap")):
            with self.assertRaises(ValueError):
                check("prune.tex", a, b.replace(old, new))

    def test_image(self):
        from structure import neighborhood_paper as check
        a = r"\[F(U)=\{y\in V(G):x\to y\text{ for some }x\in U\}\]"
        b = r"\[F(U)=\{y\in V(G):x\to y\text{ 对某个 }x\in U\text{ 成立}\}\]"
        check("extremal.tex", a, b)
        for old, new in (("某个", "任意"), ("x\\to y", "y\\to x"), ("in U", "in X")):
            with self.assertRaises(ValueError):
                check("extremal.tex", a, b.replace(old, new))

    def test_bibliography_locator(self):
        from structure import neighborhood_paper as check
        a = r"See \cite[Section~5, Theorem~1]{K}."
        b = r"见文献~\cite[第~5 节定理~1]{K}。"
        check("intro.tex", a, b)
        for old, new in (("5", "6"), ("1", "2"), ("K", "B")):
            with self.assertRaises(ValueError):
                check("intro.tex", a, b.replace(old, new))

    def test_augmented_graph(self):
        from structure import neighborhood_paper as check
        a = (r"\begin{tikzpicture}\draw (c) -- node[edge label] {conflict} (r);"
             r"\draw[dashed] (r) -- node[edge label] {covers $z$} (zr);\end{tikzpicture}")
        b = a.replace("conflict", "冲突").replace("covers", "覆盖")
        check("fig.tex", a, b)
        for old, new in (("冲突", "覆盖"), ("$z$", "$x$"), ("(zr)", "(zl)"), ("dashed", "solid")):
            with self.assertRaises(ValueError):
                check("fig.tex", a, b.replace(old, new))


class EuclideanRamsey(unittest.TestCase):
    def test_orbit_condition(self):
        from structure import euclidean_ramsey_paper as check
        a = r"\[c(w_xw_y^{-1})\le\delta m\quad\text{whenever }x,y\text{ belong to the same }H\text{-orbit}.\]"
        b = r"\[c(w_xw_y^{-1})\le\delta m\quad\text{只要 }x,y\text{ 属于同一条 }H\text{-轨道}.\]"
        check("groups.tex", a, b)
        for old, new in (("只要", "只有"), ("同一条", "不同的"), ("y^{-1}", "y"), ("H", "G")):
            with self.assertRaises(ValueError):
                check("groups.tex", a, b.replace(old, new))

    def test_ordered_tensor(self):
        from structure import euclidean_ramsey_paper as check
        a = r"\[(p_i\otimes1)^T P(1\otimes p_i)=0.\]"
        check("intro.tex", a, a)
        with self.assertRaises(ValueError):
            check("intro.tex", a, a.replace(r"p_i\otimes1", r"1\otimes p_i"))

    def test_footnote_and_locator(self):
        from structure import euclidean_ramsey_paper as check
        a = r"See \cite[proof of Theorem~A.2]{P}.\footnote{Details.}"
        b = r"见文献~\cite[定理~A.2 的证明]{P}。\footnote{详见原文。}"
        check("intro.tex", a, b)
        for old, new in ((" 的证明", ""), ("A.2", "A.3"), (r"\footnote", "")):
            with self.assertRaises(ValueError):
                check("intro.tex", a, b.replace(old, new))

    def test_path_figure(self):
        from structure import euclidean_ramsey_paper as check
        a = (r"\begin{tikzpicture}\node (scale) {Squared-distance factor: $t(1/t)=1$.};"
             r"\draw[flow] (line) -- (scale);\end{tikzpicture}")
        b = a.replace("Squared-distance factor: $t(1/t)=1$.", "距离平方的倍数为 $t(1/t)=1$。")
        check("fig.tex", a, b)
        for old, new in (("平方", ""), ("1/t", "t"), ("(line)", "(endpoint)")):
            with self.assertRaises(ValueError):
                check("fig.tex", a, b.replace(old, new))


class HigherDistances(unittest.TestCase):
    def test_motion_bound(self):
        from structure import hd_paper as check
        a = r"\[ |P\cap L|\le 2M\le2A \qquad\text{for every affine line }L. \]"
        b = a.replace("for every affine line ", "对每条仿射直线 ")
        check("sections/motions.tex",a,b)
        for x,y in (("每条","某条"), ("2M","M"), (r"\le",r"\ge")):
            with self.assertRaises(ValueError):
                check("sections/motions.tex",a,b.replace(x,y))

    def test_sparse_direction(self):
        from structure import hd_paper as check
        a = r"\[ \pi_p(q)\in C_p\quad\hbox{or}\quad\pi_q(p)\in C_q. \]"
        b = a.replace("or", "或")
        check("sections/introduction.tex",a,b)
        for x,y in (("或","且"), ("C_q","C_p"), ("q(p)","p(q)")):
            with self.assertRaises(ValueError):
                check("sections/introduction.tex",a,b.replace(x,y))

    def test_locator_and_footnote(self):
        from structure import hd_paper as check
        a = r"\footnote{x \cite[Theorem~1.1 and Sections~2--4]{guthkatz2015}}"
        b = r"\footnote{甲 \cite[定理~1.1 和第~2--4 节]{guthkatz2015}}"
        check("sections/introduction.tex",a,b)
        for x,y in (("footnote","textit"), ("1.1","1.2"), ("2--4","2--3")):
            with self.assertRaises(ValueError):
                check("sections/introduction.tex",a,b.replace(x,y))

    def test_depth_and_profile(self):
        from structure import hd_paper as check
        a = r"\input{sections/depth}\begin{tikzpicture}\node at (1,2) {Carrier dimension $l=d-j$};\end{tikzpicture}"
        b = a.replace("Carrier dimension", "承载簇的维数")
        check("sections/sparse-cones.tex",a,b)
        for x,y in (("1,2","1,3"), ("d-j","j-d"), ("depth","approximation"), ("维数","次数")):
            with self.assertRaises(ValueError):
                check("sections/sparse-cones.tex",a,b.replace(x,y))


class VanDerWaerden(unittest.TestCase):
    def test_parity_and_quantifier(self):
        from structure import wd_paper as compare
        a = r"\[ b-2,\text{if $b$ is even} \quad\hbox{or}\quad u_j=0\text{ for all }j. \]"
        b = r"\[ b-2,\text{若 $b$ 为偶数} \quad\hbox{或}\quad u_j=0\text{ 对所有 }j. \]"
        compare("sections/07-transfers.tex",a,b)
        for x,y in (("偶数","奇数"), ("对所有","对某个"), ("或","且"), ("b-2","b-1")):
            with self.assertRaises(ValueError):
                compare("sections/07-transfers.tex",a,b.replace(x,y))

    def test_locator_and_order(self):
        from structure import wd_paper as compare
        a = r"\Cref{a,b} \cite[Lemma~2.1 and Proposition~2.4]{hunter}"
        b = r"\Cref{a,b} \cite[引理~2.1 和命题~2.4]{hunter}"
        compare("sections/02-setup.tex",a,b)
        for x,y in (("2.4","2.1"), ("a,b","b,a"), ("引理","定理")):
            with self.assertRaises(ValueError):
                compare("sections/02-setup.tex",a,b.replace(x,y))

    def test_sigma_algebra(self):
        from structure import wd_paper as compare
        a = "the joint sigma-algebra"
        b = r"共同生成的\ensuremath{\sigma}-代数"
        compare("sections/04-outer.tex",a,b)
        with self.assertRaises(ValueError):
            compare("sections/04-outer.tex",a,b.replace(r"\sigma",r"\Sigma"))

    def test_half_lines(self):
        from structure import wd_paper as compare
        a = r"\begin{tikzpicture}\node at (1,0) {at most $2$ points per piece.};\end{tikzpicture}"
        b = a.replace("at most $2$ points per piece.","故每段至多有 $2$ 个点。")
        compare("figures/norm-band.tex",a,b)
        for x,y in (("1,0","0,1"), ("至多","至少"), ("$2$","$1$")):
            with self.assertRaises(ValueError):
                compare("figures/norm-band.tex",a,b.replace(x,y))


class ArithmeticProgressions(unittest.TestCase):
    def test_indicator_qualifiers(self):
        from structure import ap_paper as compare
        a = r"\[ \E_U 1_{\rm boundary}\,1_{\rm current\ strict}\le e_j+\delta. \]"
        b = r"\[ \E_U 1_{\text{边界}}\,1_{\text{当前严格约束}}\le e_j+\delta. \]"
        compare("sections/04-scalar.tex",a,b)
        for v in (b.replace("严格","扩大"), b.replace("e_j","e_i"), b.replace(r"\le",r"\ge")):
            with self.assertRaises(ValueError):
                compare("sections/04-scalar.tex",a,v)

    def test_rank_event(self):
        from structure import ap_paper as compare
        a = r"\[ \Pr(\text{full rank and exponent}>B)\le e^{-p}. \]"
        b = a.replace("full rank and exponent","满秩且幂指数")
        compare("foundations/06-cube.tex",a,b)
        for text in ("降秩且幂指数", "满秩或幂指数", "满秩且指数"):
            with self.assertRaises(ValueError):
                compare("foundations/06-cube.tex",a,b.replace("满秩且幂指数",text))

    def test_reference(self):
        from structure import ap_paper as compare
        a = r"\cite[Theorem~5.4 and Corollary~5.5]{SchoenSisask2016}"
        b = r"\cite[定理~5.4 和推论~5.5]{SchoenSisask2016}"
        compare("sections/00-introduction.tex",a,b)
        with self.assertRaises(ValueError):
            compare("sections/00-introduction.tex",a,b.replace("5.5","5.4"))

    def test_residual(self):
        from structure import ap_paper as compare
        a = r"\begin{tikzpicture}\node at (1,0) {Residual coordinates};\end{tikzpicture}"
        b = a.replace("Residual coordinates","余量坐标")
        compare("foundations/figures/patch-coordinates.tex",a,b)
        for modified in (b.replace("余量","整数"), b.replace("1,0","0,1")):
            with self.assertRaises(ValueError):
                compare("foundations/figures/patch-coordinates.tex",a,modified)


class EuclideanPlane(unittest.TestCase):
    def test_circle_quantifier(self):
        from structure import euclidean_paper as compare
        en = r"\[ \sigma(A\cap I)>0\text{ for every open arc }I\ni a \]"
        zh = en.replace(" for every open arc ", " 对每条开弧 ")
        compare("sections/transitions.tex", en, zh)
        for bad in (zh.replace("每条", "某条"), zh.replace(">", "<"), zh.replace("I", "J")):
            with self.assertRaises(ValueError):
                compare("sections/transitions.tex", en, bad)

    def test_placement_options(self):
        from structure import tikz_prose
        en = r"\path[draw, line width=.25pt] (0,0) -- node[above right=2pt] {above right} (1,0);"
        self.assertEqual(tikz_prose(en),
                         r"\path[draw, width=.25pt] (0,0) -- node[aboveright=2pt] {above right} (1,0);")

    def test_law_citation(self):
        from structure import euclidean_paper as compare
        en = r"\citet[Theorem~G.2.1 and Proposition~G.2.2(ii)]{Bekka2008}"
        zh = r"\citet[定理~G.2.1 和命题~G.2.2(ii)]{Bekka2008}"
        compare("sections/spectral.tex", en, zh)
        with self.assertRaises(ValueError):
            compare("sections/spectral.tex", en, zh.replace("(ii)", "(i)"))

    def test_coordinate_boxes(self):
        from structure import euclidean_paper as compare
        en = r"\begin{tabular}{cr} \(B\)&\(-0.0045\)\\ \end{tabular}"
        compare("sections/angular.tex", en, en)
        with self.assertRaises(ValueError):
            compare("sections/angular.tex", en, en.replace("-0.0045", "0.0045"))

    def test_placement(self):
        from structure import euclidean_paper as compare
        en = r"\begin{tikzpicture}\draw (0,0)--(1,0);\end{tikzpicture}"
        with self.assertRaises(ValueError):
            compare("figures/moser-placement.tex", en, en.replace("(1,0)", "(2,0)"))


class ListColoring(unittest.TestCase):
    def test_eligible_set(self):
        from structure import list_coloring_paper as compare
        en = r"\[ \sum_{v\in I}w(v)\le 1\text{ for every stable set }I \]"
        zh = en.replace(" for every stable set ", " 对每个稳定集 ")
        compare("sections/02-preliminaries.tex", en, zh)
        for bad in (zh.replace("每个", "某个"), zh.replace("le", "ge"), zh.replace("w(v)", "w(I)")):
            with self.assertRaises(ValueError):
                compare("sections/02-preliminaries.tex", en, bad)

    def test_drawing_keys(self):
        from structure import tikz_prose
        src = r"\draw[rounded corners,fill=blue] (b2.south west)--(j12.north east);"
        self.assertEqual(tikz_prose(src), r"\draw[rounded-corners,fill=blue] (b2.southwest)--(j12.northeast);")
        label = r"\node at (1,0) {north east and rounded corners};"
        self.assertEqual(tikz_prose(label), label)

    def test_two_paths(self):
        from structure import list_coloring_paper as compare
        en = r"\begin{tikzpicture}\node at (4.5,4.45) {\(\mathcal Q_1\): two paths per start};\end{tikzpicture}"
        zh = en.replace(": two paths per start", "，每个起点两条路")
        compare("figures/separability.tex", en, zh)
        for bad in (zh.replace("两", "三"), zh.replace("Q_1", "Q_2"), zh.replace("4.45", "4.35")):
            with self.assertRaises(ValueError):
                compare("figures/separability.tex", en, bad)

    def test_routing_locators(self):
        from structure import list_coloring_paper as compare
        en = r"\cite[Definition~2.4 and Lemmas~2.5--2.6]{Postle2020}"
        zh = r"\cite[定义~2.4 和引理~2.5--2.6]{Postle2020}"
        compare("sections/06-routing.tex", en, zh)
        for bad in (zh.replace("引理", "定理"), zh.replace("2.5", "2.6"), zh.replace("2020", "2021")):
            with self.assertRaises(ValueError):
                compare("sections/06-routing.tex", en, bad)


class VerdiereMatrices(unittest.TestCase):
    def test_admissible_matrix(self):
        from structure import verdiere_paper as compare
        en = r"\[ M\text{ is well-signed for }G,\quad n_-(M)=1,\quad M\text{ has the Strong Arnold Property} \]"
        zh = r"\[ M\text{ 符合 }G\text{ 的符号条件},\quad n_-(M)=1,\quad M\text{ 具有强阿诺德性质} \]"
        compare("sections/01-introduction.tex", en, zh)
        for bad in (zh.replace("强", ""), zh.replace("n_-", "n_+"), zh.replace("G", "H")):
            with self.assertRaises(ValueError):
                compare("sections/01-introduction.tex", en, bad)

    def test_cuts_and_labels(self):
        from structure import verdiere_paper as compare
        en = r"\begin{tikzpicture}\draw[dashed,thick] (4.85,-.9)--(4.85,2.4);\node at (4.85,-.92) {cut edge $xy$};\end{tikzpicture}"
        zh = en.replace("cut edge", "割边")
        compare("sections/matrix-trees.tex", en, zh)
        for bad in (zh.replace("dashed", "solid"), zh.replace("xy", "yz"), zh.replace("割边", "边")):
            with self.assertRaises(ValueError):
                compare("sections/matrix-trees.tex", en, bad)

    def test_first_gram(self):
        from structure import verdiere_paper as compare
        en = r"\[ A_s=I-B_s,\qquad B_s\ge0\ \text{entrywise} \]"
        zh = en.replace("entrywise", "逐项成立")
        compare("sections/matrix-rank.tex", en, zh)
        for bad in (zh.replace("-", "+"), zh.replace("ge", "le"), zh.replace("逐项", "有时")):
            with self.assertRaises(ValueError):
                compare("sections/matrix-rank.tex", en, bad)

    def test_section_equation(self):
        from structure import verdiere_paper as compare
        en = r"\citet[Section~2, equation~(11)]{CornectMartinezPedroza2025Tree}"
        zh = r"\citet[第~2 节，式~(11)]{CornectMartinezPedroza2025Tree}"
        compare("sections/matrix-trees.tex", en, zh)
        for bad in (zh.replace("(11)", "(1)"), zh.replace("2 节", "3 节")):
            with self.assertRaises(ValueError):
                compare("sections/matrix-trees.tex", en, bad)


class HadwigerBound(unittest.TestCase):
    def test_sources_bibliography(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from structure import compare
        with TemporaryDirectory() as tmp:
            en, zh = (Path(tmp)/k for k in ("en", "zh"))
            (en/"sources").mkdir(parents=True)
            zh.mkdir()
            main = (r"\documentclass{article}"+"\n"+r"\title{Coloring}"+"\n"+r"\author{Test}"+"\n"+r"\date{2026}"+"\n"
                    r"\begin{document}\maketitle\begin{abstract}Text.\end{abstract}"
                    r"See~\citep{g}.\bibliographystyle{plainnat}"
                    r"\bibliography{sources/references}\end{document}")
            target = (r"\documentclass{ctexart}"+"\n"+r"\title{染色}"+"\n"+r"\author{Test}"+"\n"+r"\date{2026}"+"\n"
                      r"\begin{document}\maketitle\begin{abstract}正文。\end{abstract}"
                      r"见~\citep{g}。\input{references}\end{document}")
            bbl = "\\begin{thebibliography}{1}\n\n\\bibitem{g}\nA. Graphs. 2026."
            tail = "\n\n\\end{thebibliography}\n"
            for d, name, data in ((en, "main.tex", main), (zh, "main.tex", target),
                                  (en, "sources/references.bib", "@book{g, title={Graphs}}\n"),
                                  (en, "main.bbl", bbl+tail),
                                  (zh, "references.tex", bbl+"\n译名《图》。"+tail)):
                (d/name).write_bytes(data.encode())
            report = compare(en, zh)
            self.assertTrue(report["ok"], report["errors"])
            (en/"main.tex").write_bytes(main.replace("plainnat", "plain").encode())
            with self.assertRaisesRegex(ValueError, "Unexpected BibTeX style"):
                compare(en, zh)

    def test_caps(self):
        from structure import hadwiger_paper as compare
        en = r"\[\PP\{\text{all those images equal prescribed vectors}\}\le 2^{-(1-\epsilon)tN}\]"
        zh = en.replace("all those images equal prescribed vectors", "所有这些像都等于指定的向量")
        compare("sections/03-frame-laws.tex", en, zh)
        for bad in (zh.replace("所有", "部分"), zh.replace("1-", "1+"), zh.replace("tN", "t")):
            with self.assertRaises(ValueError):
                compare("sections/03-frame-laws.tex", en, bad)

    def test_locators(self):
        from structure import hadwiger_paper as compare
        en = r"\citet[Theorem~2.5.3 and Lemma~11.6.1]{cover2006}"
        zh = r"\citet[定理~2.5.3和引理~11.6.1]{cover2006}"
        compare("sections/09-histograms.tex", en, zh)
        for bad in (zh.replace("引理", "定理"), zh.replace("11.6", "11.7")):
            with self.assertRaises(ValueError):
                compare("sections/09-histograms.tex", en, bad)

    def test_four_holes(self):
        from structure import hadwiger_paper as compare
        en = r"\begin{tikzpicture}\draw[dashed] (a1)--(b2);\node at (0,1) {unit \(A\)};\end{tikzpicture}"
        zh = en.replace("unit", "单元")
        compare("sections/01-introduction.tex", en, zh)
        for bad in (zh.replace("dashed", "solid"), zh.replace("b2", "b1"), zh.replace("A", "B")):
            with self.assertRaises(ValueError):
                compare("sections/01-introduction.tex", en, bad)

    def test_ledger(self):
        from structure import hadwiger_paper as compare
        en = r"\begin{tabular}{ll}Effective space & \(\dim C_i\le K^2\)\\\end{tabular}"
        zh = en.replace("Effective space", "有效空间")
        compare("sections/14-parameters.tex", en, zh)
        for bad in (zh.replace("K^2", "K"), zh.replace("& ", "").replace(r"\\", r"&\\")):
            with self.assertRaises(ValueError):
                compare("sections/14-parameters.tex", en, bad)

    def test_component_signs(self):
        from structure import hadwiger_paper as compare
        en = r"\[\pair{\text{plus}(1,\xi,\upsilon)}{\text{minus}(1,\xi',\upsilon')}\]"
        zh = en.replace("plus", "正").replace("minus", "负")
        compare("sections/08-preparation.tex", en, zh)
        with self.assertRaises(ValueError):
            compare("sections/08-preparation.tex", en, zh.replace("负", "正"))


class BorsukCover(unittest.TestCase):
    def test_support(self):
        from structure import borsuk_paper as compare
        en = r"\[I\subseteq S(x)\ \text{for some }x\in\mathbb P(V).\]"
        zh = en.replace("for some", "对某个").replace("(V)", r"(V)\text{ 成立}")
        compare("sections/geometry.tex", en, zh)
        for bad in (zh.replace("某个", "每个"), zh.replace("subseteq", "supseteq")):
            with self.assertRaises(ValueError):
                compare("sections/geometry.tex", en, bad)

    def test_cycle(self):
        from structure import borsuk_paper as compare
        en = r"\[\sum_{I\text{ a facet of }K} I\]"
        zh = r"\[\sum_{I\text{ 是 }K\text{ 的极大面}} I\]"
        compare("sections/topology.tex", en, zh)
        for bad in (zh.replace("极大", "极小"), zh.replace("K", "L")):
            with self.assertRaises(ValueError):
                compare("sections/topology.tex", en, bad)

    def test_locators(self):
        from structure import borsuk_paper as compare
        en = r"\cite[Section~5, Theorem~2]{ArnouxMarin1991}"
        zh = r"\cite[第~5 节、定理~2]{ArnouxMarin1991}"
        compare("sections/introduction.tex", en, zh)
        for bad in (zh.replace("定理", "推论"), zh.replace("5", "4"), zh.replace("2", "3")):
            with self.assertRaises(ValueError):
                compare("sections/introduction.tex", en, bad)

    def test_multiline(self):
        from structure import borsuk_paper as compare
        en = "\\cite[Proposition~2B.6 and\n Corollary~2B.7]{Hatcher2002}"
        zh = r"\cite[命题~2B.6和推论~2B.7]{Hatcher2002}"
        compare("sections/topology.tex", en, zh)
        with self.assertRaises(ValueError):
            compare("sections/topology.tex", en, zh.replace("和", "或"))

    def test_links(self):
        from structure import borsuk_paper as compare
        en = r"\begin{tikzpicture}\node at (1,2) {(c) Link at $b$};\node at (1,0) {absent};\end{tikzpicture}"
        zh = en.replace("Link at $b$", "$b$ 处的链环").replace("absent", "不存在")
        compare("figures/six-label-paths.tex", en, zh)
        for bad in (zh.replace("不", ""), zh.replace("$b$", "$a$"), zh.replace("(1,2)", "(1,3)")):
            with self.assertRaises(ValueError):
                compare("figures/six-label-paths.tex", en, bad)


class TranslationalTile(unittest.TestCase):
    def test_word_conditions(self):
        from structure import tiling_paper as compare
        en = r"\[p\mid x\text{ and }p^2\nmid x\quad\text{in }\Fp\]"
        zh = r"\[p\mid x\text{ 且 }p^2\nmid x\quad\text{在 }\Fp\text{ 中}\]"
        compare("sections/02-word-rule.tex", en, zh)
        for bad in (zh.replace("且", "或"), zh.replace(r"\nmid", r"\mid"), zh.replace("^2", "^3")):
            with self.assertRaises(ValueError):
                compare("sections/02-word-rule.tex", en, bad)

    def test_locators(self):
        from structure import tiling_paper as compare
        en = r"\citet[Theorem~4.7, Lemma~4.8, and Section~4.2]{GTUndecidable}"
        zh = r"\citet[定理~4.7、引理~4.8及第~4.2 节]{GTUndecidable}"
        compare("sections/02-word-rule.tex", en, zh)
        for bad in (zh.replace("引理", "定理"), zh.replace("4.8", "4.9"), zh.replace("4.2", "4.3")):
            with self.assertRaises(ValueError):
                compare("sections/02-word-rule.tex", en, bad)

    def test_assembly(self):
        from structure import tiling_paper as compare
        en = r"\begin{tikzpicture}\node at (1,2) {construct a solution, then a tiling};\end{tikzpicture}"
        zh = en.replace("construct a solution, then a tiling", "先构造解，再构造铺砌")
        compare("figures/proof-route.tex", en, zh)
        for bad in (zh.replace("解", "反例"), zh.replace("(1,2)", "(2,1)")):
            with self.assertRaises(ValueError):
                compare("figures/proof-route.tex", en, bad)

    def test_seed_labels(self):
        from structure import tiling_paper as compare
        en = r"\begin{tabular}{llll}Region & Inactive seeds & Label space & Number of copies\\$S_0$ & $\eta_1,\eta_2$ & $\Zmod2\times\Zmod3$ & $(D-7)/6$\\\end{tabular}"
        zh = en.replace("Region & Inactive seeds & Label space & Number of copies", "区域 & 非活动种子 & 标号空间 & 副本数")
        compare("sections/05-common-solution.tex", en, zh)
        for bad in (zh.replace("非", ""), zh.replace("D-7", "D+7"), zh.replace("eta_2", "eta_1")):
            with self.assertRaises(ValueError):
                compare("sections/05-common-solution.tex", en, bad)


class TripleMixing(unittest.TestCase):
    def test_refinement_and_role(self):
        from structure import triple_mixing as compare
        en = r"\[\sigma_n\text{ refines }\pi_n,\quad\text{in a \(B\) role}\]"
        zh = r"\[\sigma_n\text{ 细于 }\pi_n,\quad\text{在 \(B\) 角色中}\]"
        compare("sections/rows.tex", en, zh)
        for bad in (zh.replace("细于", "粗于"), zh.replace(r"\(B", r"\(U"), zh.replace("pi_n", "pi_m")):
            with self.assertRaises(ValueError):
                compare("sections/rows.tex", en, bad)

    def test_citation_and_summation(self):
        from structure import triple_mixing as compare
        en = r"\[\sum_{I\ {\rm used\ at}\ s}x_I\] Equation~\Heq{19} of \cite[Section~7, Side estimate]{H}"
        zh = r"\[\sum_{I\ {\text{用在深度}}\ s}x_I\] 式~\Heq{19}，见 \cite[第~7 节，侧项估计]{H}"
        compare("sections/localization.tex", en, zh)
        for bad in (zh.replace("19", "18"), zh.replace("用在", "不在"), zh.replace("7 节", "6 节")):
            with self.assertRaises(ValueError):
                compare("sections/localization.tex", en, bad)

    def test_depth_diagram(self):
        from structure import triple_mixing as compare
        en = r"\begin{tikzpicture}\node at (1,2) {common test cell};\end{tikzpicture}"
        zh = en.replace("common test cell", "公共检验单元")
        compare("figures/frozen-depths.tex", en, zh)
        for bad in (zh.replace("公共检验单元", "实际使用"), zh.replace("1,2", "2,1")):
            with self.assertRaises(ValueError):
                compare("figures/frozen-depths.tex", en, bad)

    def test_table(self):
        from structure import triple_mixing as compare
        en = r"\begin{tabular}{lc}Piece & Observation depth\\Initial sum $q_0$ & $s+h_0$\\\end{tabular}"
        zh = en.replace("Piece & Observation depth", "部分 & 观测深度").replace("Initial sum", "初始和")
        compare("sections/rows.tex", en, zh)
        for bad in (zh.replace("观测", "支集"), zh.replace("s+h", "s-h")):
            with self.assertRaises(ValueError):
                compare("sections/rows.tex", en, bad)


class DistinctSlopes(unittest.TestCase):
    def test_counting_roles(self):
        from structure import distinct_slopes as compare
        en = r"\[M_i^G=|\mathcal A_i^G|\quad\text{for core roles},\qquad n\text{ on the grid}.\]"
        zh = en.replace("for core roles", "对核心角色").replace("on the grid", "在网格上")
        compare("sections/arithmetic.tex", en, zh)
        for bad in (zh.replace("核心角色", "侧项"), zh.replace("在网格上", "不在网格上"), zh.replace("M_i", "M_j")):
            with self.assertRaises(ValueError):
                compare("sections/arithmetic.tex", en, bad)

    def test_summation_conditions(self):
        from structure import distinct_slopes as compare
        en = r"\[\sum_{G\ {\rm current}}\sum_{m\ {\rm core}}c_{m,G}\]"
        zh = r"\[\sum_{G\ {\text{为当前组}}}\sum_{m\ {\text{为核心模式}}}c_{m,G}\]"
        compare("sections/analytic.tex", en, zh)
        for bad in (zh.replace("为当前组", "被选中"), zh.replace("为核心模式", "为侧项"), zh.replace("m,G", "G,m")):
            with self.assertRaises(ValueError):
                compare("sections/analytic.tex", en, bad)

    def test_scope_and_citation(self):
        from structure import distinct_slopes as compare
        en = r"\[0\quad\text{for every rational }c\in[1,2].\] \cite[Section~6.3--6.4, especially Lemma~6.3]{V}"
        zh = r"\[0\quad\text{对每个有理数 }c\in[1,2].\] \cite[第~6.3--6.4 节，特别是引理~6.3]{V}"
        compare("sections/transfer.tex", en, zh)
        for bad in (zh.replace("每个", "某个"), zh.replace("6.3]", "6.4]"), zh.replace("引理", "命题")):
            with self.assertRaises(ValueError):
                compare("sections/transfer.tex", en, bad)


class FourfoldErgodic(unittest.TestCase):
    def test_row_and_column(self):
        from structure import fourfold_ergodic as compare
        name = "sections/06-activation.tex"
        en = r"\begin{tikzpicture}\node[blue] at (2,-2) {$q\text{ uses row }b$};\end{tikzpicture}"
        zh = en.replace("uses row", "用第")
        compare(name, en, zh)
        for bad in (zh.replace("2,-2", "2,-1"), zh.replace("blue", "orange"), zh.replace("用第", "用列")):
            with self.assertRaises(ValueError):
                compare(name, en, bad)

    def test_pointwise(self):
        from structure import fourfold_ergodic as compare
        en = r"\[F=0\quad\text{for almost every }y\in K_*.\] \cite[Theorems~1.1 and~1.2]{A}"
        zh = en.replace("for almost every", "对几乎处处的").replace("Theorems", "定理").replace("and", "和")
        compare("sections/07-lower-length.tex", en, zh)
        for bad in (zh.replace("几乎", ""), zh.replace("1.2", "1.3"), zh.replace("K_*", "K")):
            with self.assertRaises(ValueError):
                compare("sections/07-lower-length.tex", en, bad)


class PointwiseMultiple(unittest.TestCase):
    def test_square(self):
        from structure import pointwise_multiple as compare
        en = r"\[\colorbox{blue!10}{$y_{1b}$}\quad\text{column }b\]\caption{Square.}"
        zh = en.replace("column", "列").replace("Square.", "方阵。")
        compare("figures/square.tex", en, zh)
        for bad in (zh.replace("1b", "b1"), zh.replace("blue", "green"), zh.replace("列", "行")):
            with self.assertRaises(ValueError):
                compare("figures/square.tex", en, bad)

    def test_roles_and_quantifiers(self):
        from structure import pointwise_multiple as compare
        en = r"\[A_L\to b\quad\text{for $\mu$-almost every }x\] \cite[Theorem~2.5(ii)$'$]{J}"
        zh = en.replace("for $\\mu$-almost every", "对 $\\mu$ 几乎处处的").replace("Theorem", "定理")
        compare("sections/introduction.tex", en, zh)
        for bad in (zh.replace("几乎", ""), zh.replace("(ii)", "(i)"), zh.replace("$'$", "")):
            with self.assertRaises(ValueError):
                compare("sections/introduction.tex", en, bad)


class BernoulliConvolution(unittest.TestCase):
    def test_graph_and_locators(self):
        from structure import bernoulli_convolution as compare
        en = r"\begin{tikzpicture}\draw (a)--node {$-\sigma$} (c);\end{tikzpicture} \cite[Theorem~11]{H}"
        zh = en.replace("Theorem", "定理")
        compare("nonpisot.tex", en, zh)
        for bad in (zh.replace("11", "1"), zh.replace("-", ""), zh.replace("(a)", "(z)")):
            with self.assertRaises(ValueError):
                compare("nonpisot.tex", en, bad)

    def test_certificate(self):
        from structure import bernoulli_convolution as compare
        en = (r"\begin{tabular}{rr}1 & -1234\\\end{tabular}" "\n\n"
              r"\begin{verbatim}repeat five times: value = [value*value]\end{verbatim}")
        zh = en.replace("repeat five times:", "重复五次:")
        compare("certificate.tex", en, zh)
        for bad in (zh.replace("-1234", "1234"), zh.replace("五", "四"), zh.replace("*", "+")):
            with self.assertRaises(ValueError):
                compare("certificate.tex", en, bad)


class PositiveVolume(unittest.TestCase):
    def test_switch(self):
        from structure import positive_volume
        en = r"\begin{tikzpicture}\node {slow};\end{tikzpicture} \Cref{lem:rates}"
        zh = en.replace("slow", "慢方向")
        positive_volume("sections/04-switching.tex", en, zh)
        for bad in (zh.replace("慢", "快"), zh.replace("lem:", "thm:")):
            with self.assertRaises(ValueError):
                positive_volume("sections/04-switching.tex", en, bad)

    def test_probability(self):
        from structure import positive_volume
        en = r"\[P\{u_j=v_j\text{ for all }j\}\le\zeta^d\] \cite[\S1]{T}"
        zh = r"\[P\{u_j=v_j\text{ 对所有 }j\}\le\zeta^d\] \cite[第~1 节]{T}"
        positive_volume("sections/05-words.tex", en, zh)
        for bad in (zh.replace("所有", "某个"), zh.replace(r"\le", r"\ge"),
                    zh.replace("1 节", "2 节")):
            with self.assertRaises(ValueError):
                positive_volume("sections/05-words.tex", en, bad)

    def test_interface(self):
        from structure import positive_volume
        en = r"\toprule Law & Point \\ \bottomrule"
        zh = r"\toprule 分布 & 点 \\ \bottomrule"
        positive_volume("sections/07-obstruction.tex", en, zh)
        with self.assertRaises(ValueError):
            positive_volume("sections/07-obstruction.tex", en, zh.replace("点", "Point"))


class EntropyCounterexample(unittest.TestCase):
    def test_clock(self):
        from structure import entropy_counter
        en = r"\begin{tikzpicture}\node[phase] {Reset\\\(t\in[2,5]\)};\end{tikzpicture}"
        zh = en.replace("Reset", "复位")
        entropy_counter("clock-figure.tex", en, zh)
        for bad in (zh.replace("5", "8"), zh.replace("phase", "prep"), zh.replace("复位", "读出")):
            with self.assertRaises(ValueError):
                entropy_counter("clock-figure.tex", en, bad)

    def test_entropy_and_degree(self):
        from structure import entropy_counter
        en = r"\item \[\text{for every }x\in X.\] \cite[Theorem~2.10]{Hatcher2002}."
        zh = r"\item \[\text{对每个 }x\in X.\] \cite[定理~2.10]{Hatcher2002}。"
        entropy_counter("entropy.tex", en, zh)
        for bad in (zh.replace("每个", "某个"), zh.replace("2.10", "2.1"),
                    zh.replace(r"\item", ""), zh.replace(r"\in", r"\notin")):
            with self.assertRaises(ValueError):
                entropy_counter("entropy.tex", en, bad)


class TriangleErgodicity(unittest.TestCase):
    def test_kind_and_locator(self):
        from structure import triangle_ergodicity
        head = (r"\Crefname{lemma}{引理}{引理}\Crefname{proposition}{命题}{命题}"
                r"\Crefname{theorem}{定理}{定理}")
        en = r"\section{A}\Cref{lem:energy} \cite[Definition~3.1]{HZ}.\begingroup"
        zh = head + r"\section{甲}\Cref{lem:energy} \cite[定义~3.1]{HZ}。\begingroup"
        triangle_ergodicity(en, zh)
        for bad in (zh.replace("引理", "定理"), zh.replace("lem:", "thm:"),
                    zh.replace("3.1", "1.3")):
            with self.assertRaises(ValueError):
                triangle_ergodicity(en, bad)

    def test_limits_and_list(self):
        from structure import triangle_ergodicity
        head = (r"\Crefname{lemma}{引理}{引理}\Crefname{proposition}{命题}{命题}"
                r"\Crefname{theorem}{定理}{定理}")
        en = r"\section{A}\item \[\eps\to0,\ s\text{ fixed}.\]\begingroup"
        zh = head + r"\section{甲}\item \[\eps\to0,\ s\text{ 固定}.\]\begingroup"
        triangle_ergodicity(en, zh)
        for bad in (zh.replace("固定", "趋零"), zh.replace(r"\item", ""),
                    zh.replace(r"\eps", "s")):
            with self.assertRaises(ValueError):
                triangle_ergodicity(en, bad)


class TriangleWeakMixing(unittest.TestCase):
    def test_phase_and_quantifier(self):
        from structure import weak_mixing_sections
        name = "sections/geometry.tex"
        en = r"\[f\circ\Phi_t=e^{i\lambda t}f\quad\text{in }L^2\quad\text{for every }t\in\R.\]"
        zh = r"\[f\circ\Phi_t=e^{i\lambda t}f\quad\text{成立于 }L^2\quad\text{对每个 }t\in\R.\]"
        weak_mixing_sections(name, en, zh)
        for bad in (zh.replace("每个", "几乎每个"), zh.replace("{i", "{-i"),
                    zh.replace("L^2", "L^1")):
            with self.assertRaises(ValueError):
                weak_mixing_sections(name, en, bad)

    def test_companion_and_weak_convergence(self):
        from structure import weak_mixing_sections
        name = "sections/rigidity.tex"
        en = r"See \cite[Sections~4--5]{Companion}.\[YAw_\eps\rightharpoonup0\quad\text{in }L^2(SM).\]"
        zh = r"见 \cite[第~4--5 节]{Companion}。\[YAw_\eps\rightharpoonup0\quad\text{成立于 }L^2(SM).\]"
        weak_mixing_sections(name, en, zh)
        for bad in (zh.replace("4--5", "4--6"), zh.replace("rightharpoonup", "to"),
                    zh.replace("Companion", "FM")):
            with self.assertRaises(ValueError):
                weak_mixing_sections(name, en, bad)


class BoundedPersistence(unittest.TestCase):
    def test_active_at(self):
        from structure import persistence_sections
        name = "sections/03-dynamics.tex"
        en = r"\[x\in B_h,\ \lambda\text{ active at }x\]"
        zh = r"\[x\in B_h,\ \lambda\text{ 活动于 }x\]"
        persistence_sections(name, en, zh)
        for wrong in (zh.replace("活动于", "不活动于"), zh.replace("B_h", "B_H")):
            with self.assertRaises(ValueError):
                persistence_sections(name, en, wrong)

    def test_preprint_locator(self):
        from structure import persistence_sections
        name = "sections/01-introduction.tex"
        en = r"See \cite[Section~8, final remark, p.~81]{Craciun2026}."
        zh = r"见 \cite[第~8 节末注，第~81 页]{Craciun2026}。"
        persistence_sections(name, en, zh)
        for bad in (zh.replace("81", "18"), zh.replace("2026", "2019")):
            with self.assertRaises(ValueError):
                persistence_sections(name, en, bad)


class UniformPermanence(unittest.TestCase):
    def test_increase(self):
        from structure import uniform_permanence
        name = "sections/trapping.tex"
        source = r"See \cite[Section~3]{O}. \[r\cdot f(x)>0\quad\text{if }r\notin S^\perp.\]"
        text = r"见 \cite[第~3 节]{O}。\[r\cdot f(x)>0\quad\text{若 }r\notin S^\perp.\]"
        uniform_permanence(name, source, text)
        for bad in (text.replace("若", "除非"), text.replace(">", "<"),
                    text.replace(r"\notin", r"\in"), text.replace("3", "4")):
            with self.assertRaises(ValueError):
                uniform_permanence(name, source, bad)

    def test_endpoints(self):
        from structure import uniform_permanence
        name = "figures/intervals.tex"
        source = r"\begin{tikzpicture}\fill (0.6,2.5) circle (0.07);\end{tikzpicture}"
        uniform_permanence(name, source, source)
        for bad in (source.replace("0.6", "1.6"), source.replace("fill", "draw")):
            with self.assertRaises(ValueError):
                uniform_permanence(name, source, bad)


class EntropyRate(unittest.TestCase):
    def test_entropy(self):
        from structure import entropy_rate
        name = "sections/types.tex"
        source = r"See \cite[Section~6.4, Lemma~6.6]{A}. \[d\chi<h,\quad 0<|r_i|<1.\]"
        text = r"见 \cite[第~6.4 节，引理~6.6]{A}。\[d\chi<h,\quad 0<|r_i|<1.\]"
        entropy_rate(name, source, text)
        for bad in (text.replace("6.4", "6.5"), text.replace("{A}", "{B}"),
                    text.replace("<h", r"\le h"), text.replace("|r_i|", "r_i")):
            with self.assertRaises(ValueError):
                entropy_rate(name, source, bad)

    def test_host_book(self):
        from structure import entropy_rate
        source = r"\bibitem{Simon1996} \newblock In {\em Ergodic Theory and {$\mathbb Z^d$} Actions}"
        text = source + "\n" + r"译名《重叠的柱集——由动力系统定义的 Cantor 集的大小》（载《遍历论与 $\mathbb Z^d$ 作用》）。"
        entropy_rate("main.bbl", source, text)
        for bad in (text.replace("^d", "^n"), text.replace("Cantor", "Borel"), text.replace("1996", "1997")):
            with self.assertRaises(ValueError):
                entropy_rate("main.bbl", source, bad)

    def test_window(self):
        from structure import entropy_rate
        name = "sections/windows.tex"
        source = r"\begin{tikzpicture}\node at (3,0.15) {band $i$};\end{tikzpicture}"
        text = source.replace("band", "尺度带")
        entropy_rate(name, source, text)
        for bad in (text.replace("3,0.15", "2,0.15"), text.replace("$i$", "$j$")):
            with self.assertRaises(ValueError):
                entropy_rate(name, source, bad)


class BilliardRigidity(unittest.TestCase):
    def test_moment(self):
        from structure import billiard_rigidity
        name = "sections/09-model.tex"
        en = r"\[m(1)=1,\quad m(D)\le D^{-1},\quad\log m\text{ is convex as a function of }D.\]"
        zh = r"\[m(1)=1,\quad m(D)\le D^{-1},\quad\log m\text{ 是 }D\text{ 的凸函数}.\]"
        billiard_rigidity(name, en, zh)
        for bad in (zh.replace("凸", "凹"), zh.replace("-1", "1"), zh.replace(r"\le", r"\ge")):
            with self.assertRaises(ValueError):
                billiard_rigidity(name, en, bad)

    def test_mesh(self):
        from structure import billiard_rigidity
        name = "figures/mesh.tex"
        en = r"\begin{tikzpicture}\node at (0,1) {target point};\end{tikzpicture}"
        zh = en.replace("target point", "目标点")
        billiard_rigidity(name, en, zh)
        for bad in (zh.replace("目标点", "顶点"), zh.replace("0,1", "1,0")):
            with self.assertRaises(ValueError):
                billiard_rigidity(name, en, bad)

    def test_terms(self):
        from structure import billiard_rigidity
        name = "sections/10-odd-slice.tex"
        en = r"See \Cref{sec:model}, \cite[Chapter~I, Lemma~1.2]{R}. \[N\ge3\text{ odd}\]"
        zh = r"见 \Cref{sec:model} 和 \cite[第~I 章，引理~1.2]{R}。\[N\ge3\text{ 为奇数}\]"
        billiard_rigidity(name, en, zh)
        for bad in (zh.replace("奇数", "偶数"), zh.replace("1.2", "2.1"),
                    zh.replace("sec:model", "sec:odd"), zh.replace("{R}", "{T}")):
            with self.assertRaises(ValueError):
                billiard_rigidity(name, en, bad)


class CausticCollar(unittest.TestCase):
    def test_twist_and_locator(self):
        from structure import caustic_collar
        name = "sections/geometry.tex"
        en = r"See \citet[Appendix, Proposition~A.1]{FS}. \[G^q(x)>x\quad\text{for every }x.\]"
        zh = r"见 \citet[附录，命题~A.1]{FS}。\[G^q(x)>x\quad\text{对每个 }x.\]"
        caustic_collar(name, en, zh)
        for bad in (zh.replace("每个", "某个"), zh.replace("A.1", "A.2"), zh.replace(">", "<"),
                    zh.replace("citet", "cite"), zh.replace("FS", "NB")):
            with self.assertRaises(ValueError):
                caustic_collar(name, en, bad)

    def test_final_residual_domain(self):
        from structure import caustic_collar
        name = "sections/joint.tex"
        en = r"\[E(V+\Delta V)-E(V)-E_V(\Delta V)=O(\eps^2)\quad\hbox{on }\mathcal D_{20}^{1},\]"
        zh = r"\[E(V+\Delta V)-E(V)-E_V(\Delta V)=O(\eps^2)\quad\hbox{在 }\mathcal D_{20}^{1}\hbox{ 上},\]"
        caustic_collar(name, en, zh)
        for bad in (en, zh.replace("{20}", "{2}"), zh.replace("eps^2", "eps")):
            with self.assertRaises(ValueError):
                caustic_collar(name, en, bad)

    def test_domain(self):
        from structure import caustic_collar
        name = "sections/joint.tex"
        en = r"\[v=O(\eps)\quad\hbox{on }\mathcal D_{17}^{0}.\]"
        zh = r"\[v=O(\eps)\quad\hbox{在 }\mathcal D_{17}^{0}\hbox{ 上}.\]"
        caustic_collar(name, en, zh)
        with self.assertRaises(ValueError):
            caustic_collar(name, en, zh.replace("17", "18"))

    def test_envelope(self):
        from structure import caustic_collar
        name = "figures/phase-to-caustic.tex"
        en = (r"\begin{tikzpicture}\node at (0,1) {nested support envelopes};"
              r"\fill (2,0) circle (2pt);\end{tikzpicture}")
        zh = en.replace("nested support envelopes", "嵌套的支撑包络线")
        caustic_collar(name, en, zh)
        for bad in (zh.replace("嵌套的", ""), zh.replace("2pt", "5pt")):
            with self.assertRaises(ValueError):
                caustic_collar(name, en, bad)


class MultipleMixing(unittest.TestCase):
    def test_quantifier_and_locator(self):
        from structure import multiple_mixing
        name = "sections/02-reduction.tex"
        en = r"\[f\geq\delta\quad\text{for every }b.\] See \cite[p.~251]{Ryzhikov1997}."
        zh = r"\[f\geq\delta\quad\text{对每个 }b.\] 见文献~\cite[第~251 页]{Ryzhikov1997}。"
        multiple_mixing(name, en, zh)
        for bad in (zh.replace("每个", "某个"), zh.replace("251", "215"),
                    zh.replace("1997", "1996"), zh.replace(r"\geq", r"\leq"),
                    zh.replace(" 见", "\n\n见")):
            with self.assertRaises(ValueError):
                multiple_mixing(name, en, bad)

    def test_counting_measure(self):
        from structure import multiple_mixing
        name = "sections/05-labels-blocks.tex"
        en = r"Thus the measures are sigma-finite."
        zh = r"因此，这些测度都是 \ensuremath{\sigma} 有限的。"
        multiple_mixing(name, en, zh)
        with self.assertRaises(ValueError):
            multiple_mixing(name, en, "因此，这些测度都是有限的。")

    def test_arrow_and_label(self):
        from structure import multiple_mixing, tikz_prose
        name = "figures/operator-square.tex"
        node = r"\node[conditioned cell] (Pr) at (0,0) {$z=Y_{P,r}$};"
        self.assertNotIn("conditioned cell", tikz_prose(node))
        self.assertIn("conditioned cell", tikz_prose(r"\node at (0,0) {conditioned cell};"))
        en = node + r"\draw (At.west)--(As.east);\caption{At $E$, given $z$.}\label{fig:sq}"
        zh = en.replace("At $E$, given $z$.", "固定 $E$ 时，给定 $z$。")
        multiple_mixing(name, en, zh)
        for bad in (zh.replace("west", "east"), zh.replace("$z$", "$x$"),
                    zh.replace("fig:sq", "fig:rs"), zh.replace("Y_{P,r}", "Y_{P,s}")):
            with self.assertRaises(ValueError):
                multiple_mixing(name, en, bad)

    def test_probability_command(self):
        from structure import multiple_mixing
        en = r"\renewcommand{\P}{\mathbb P}"
        with self.assertRaises(ValueError):
            multiple_mixing("preamble.tex", en, en.replace("mathbb", "mathcal"))


class ThreeTorus(unittest.TestCase):
    def test_signal_and_locator(self):
        from structure import three_torus
        name = "sections/01-introduction.tex"
        en = r"Let $f$ be \emph{real}. See \cite[\S 6, p.~76]{Ulam1960}, then $g$."
        zh = r"设 $f$ 为\emph{实}函数。见文献~\cite[第~6 节，第~76 页]{Ulam1960}，再取 $g$。"
        three_torus(name, en, zh)
        for bad in (zh.replace("76", "67"), zh.replace("1960", "1961"),
                    zh.replace(r"\emph", ""), zh.replace("$f$", "$g$"),
                    zh.replace("再取", "\n\n再取")):
            with self.assertRaises(ValueError):
                three_torus(name, en, bad)

    def test_enlarged_set_and_topology(self):
        from structure import three_torus
        en = (r"\[d(x)=b_r-q(x\bmod1)\quad\hbox{on a neighborhood of the enlarged }K_r.\]"
              r"\[a\to b\quad\hbox{in }L^2.\]")
        zh = (r"\[d(x)=b_r-q(x\bmod1)\quad\hbox{在扩大的 }K_r\hbox{ 的某个邻域上}.\]"
              r"\[a\to b\quad\hbox{在 }L^2\hbox{ 中}.\]")
        name = "sections/04-blocks.tex"
        three_torus(name, en, zh)
        for value in ("b_r", "某个邻域", "L^2", "K_r", "扩大"):
            with self.assertRaises(ValueError):
                three_torus(name, en, zh.replace(value, "X"))


class QuinticLienard(unittest.TestCase):
    def test_order_and_locator(self):
        from structure import lienard
        name = "sections/arcs.tex"
        src = r"$x$ near \ref{first} for $y$ \cite[Sections~2.2--2.3]{Perko}"
        zh = r"$x$ 在式~\ref{first} 附近，取 $y$，见文献~\cite[第~2.2--2.3 节]{Perko}"
        lienard(name, src, zh)
        for bad in (zh.replace("2.3", "2.4"), zh.replace("Perko", "OT"),
                    r"$x$ 与 $y$ 均见式~\ref{first}，见文献~\cite[第~2.2--2.3 节]{Perko}"):
            with self.assertRaises(ValueError):
                lienard(name, src, bad)

    def test_endpoint_conditions(self):
        from structure import lienard
        src = r"\[ x>0\quad\hbox{whenever }m>n,\ \ell\ge1. \]"
        zh = src.replace("whenever ", "只要 ")
        lienard("sections/model.tex", src, zh)
        for bad in ("仅当 ", "只要不满足 "):
            with self.assertRaises(ValueError):
                lienard("sections/model.tex", src, zh.replace("只要 ", bad))

    def test_title_and_diagram(self):
        from structure import lienard
        src = r"\bibitem{Odani} Exactly $N$ solutions."
        zh = src + "\n译名《恰有 $N$ 个解》。"
        name = "sections/references.tex"
        lienard(name, src, zh)
        with self.assertRaises(ValueError):
            lienard(name, src, zh.replace("$N$ 个", "$n$ 个"))
        fig = r"\begin{tikzpicture}\draw (0,0)--(1,1);\end{tikzpicture}\caption{At $t$.}"
        name = "figures/half-arcs.tex"
        ok = fig.replace("At $t$.", "在 $t$ 处。")
        lienard(name, fig, ok)
        for bad in (ok.replace("1,1", "1,2"), ok.replace("$t$", "$h$")):
            with self.assertRaises(ValueError):
                lienard(name, fig, bad)


class LimitCycles(unittest.TestCase):
    def test_retirement_table(self):
        from limit_cycles import compare, events
        name = "sections/06-additive.tex"
        en = r"\toprule Case & Order\\[3pt] $r<l$ & at $r=s$\\ \bottomrule \[a>b\]"
        zh = r"\toprule 情形 & 次序\\[3pt] $r<l$ & 在 $r=s$ 处\\ \bottomrule \[a>b\]"
        compare(name, en, zh)
        self.assertEqual(events(zh)[-1], r"\[a>b\]")
        for part, replacement in (("r<l", "r>l"), ("r=s", "s=r"), ("3pt", "2pt"),
                                  ("&", ""), (r"\bottomrule", ""), ("a>b", "a<b"),
                                  (r"$r<l$ &", r"& $r<l$")):
            with self.subTest(part=part), self.assertRaises(ValueError):
                compare(name, en, zh.replace(part, replacement))

    def test_quoted_locators(self):
        from limit_cycles import compare
        en = r"\citep[\S0.3, Theorem~1 in \S0.4, and \S1.1(5)]{IY}"
        zh = r"\citep[第~0.3 节、第~0.4 节的定理~1 和第~1.1 节第~(5) 项]{IY}"
        compare("section.tex", en, zh)
        for part in ("0.3", "0.4", "定理~1", "1.1", "(5)", "IY"):
            with self.assertRaises(ValueError):
                compare("section.tex", en, zh.replace(part, "2"))
        with self.assertRaises(ValueError):
            compare("section.tex", en.replace("0.4", "0.5"), zh)

    def test_flag_indices(self):
        from limit_cycles import compare
        en = r"Z_{\text{first free}}+Z_{\text{last dependent}}"
        zh = r"Z_{\text{首个自由尺度}}+Z_{\text{最后一个依赖尺度}}"
        compare("sections/02-flags.tex", en, zh)
        for part in ("首个", "自由", "最后一个", "依赖"):
            with self.assertRaises(ValueError):
                compare("sections/02-flags.tex", en, zh.replace(part, "原先"))

        with self.assertRaises(ValueError):
            compare("sections/02-flags.tex", en, "+".join(reversed(zh.split("+"))))

    def test_limit_cycle_sequence(self):
        from limit_cycles import compare
        name = "sections/03-separation.tex"
        en = r"By \eqref{eq:flags} the \emph{gap} $g$ satisfies \[g>0.\]"
        zh = r"由式~\eqref{eq:flags} 可知\emph{间隙} $g$ 满足 \[g>0.\]"
        compare(name, en, zh)
        bad = [r"由式 $g$ 可知\emph{间隙} \eqref{eq:flags} 满足 \[g>0.\]",
               zh.replace(r"\emph{间隙}", "间隙"),
               zh.replace("g>0", "g<0"),
               zh.replace(r"\[g>0.\]", r"\[g>0.\]\[g>0.\]")]
        for changed in bad:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                compare(name, en, changed)

    def test_conditions_in_hbox(self):
        from limit_cycles import compare
        en = r"x\hbox{ sufficiently large},\quad\hbox{for every fixed }N"
        zh = r"x\hbox{ 充分大},\quad\hbox{对每个固定的 }N"
        compare("sections/02-flags.tex", en, zh)
        for part in ("充分", "每个", "固定的"):
            with self.assertRaises(ValueError):
                compare("sections/02-flags.tex", en, zh.replace(part, "某个"))
        with self.assertRaises(ValueError):
            compare("sections/02-flags.tex", en, zh.replace(r"\hbox", r"\text"))

    def test_curves_and_words(self):
        from limit_cycles import compare
        name = "figures/retained-charges.tex"
        en = (r"\begin{tikzpicture}\draw (0,0)--(2,2);"
              r"\node {fixed $a\le K$};\node {fixed $b_f\le K$};"
              r"\node {omitted\\$a>K$, $b_f>K$};"
              r"\node {schematic charge region; not to scale};\end{tikzpicture}")
        zh = (r"\begin{tikzpicture}\draw (0,0)--(2,2);"
              r"\node {固定 $a\le K$};\node {固定 $b_f\le K$};"
              r"\node {略去的区域\\$a>K$, $b_f>K$};"
              r"\node {荷数区域示意图（未按比例绘制）};\end{tikzpicture}")
        compare(name, en, zh)
        for part in ("2,2", "固定", "b_f", "略去", r"\le", ">"):
            with self.assertRaises(ValueError):
                compare(name, en, zh.replace(part, "X"))
        with self.assertRaises(ValueError):
            compare("figures/unknown.tex", en, zh)

    def test_macros(self):
        from limit_cycles import compare
        en = r"\newtheorem{assumption}[theorem]{Assumption}"
        zh = r"\newtheorem{assumption}[theorem]{假设}"
        compare("macros.tex", en, zh)
        for part in ("假设", "[theorem]", "{assumption}"):
            with self.assertRaises(ValueError):
                compare("macros.tex", en, zh.replace(part, "例"))


class StandardMap(unittest.TestCase):
    def test_reference_type_and_position(self):
        from structure import standard_map
        name = "sections/introduction.tex"
        en = r"By \cite[Conjecture~0.4]{B}, \cref{main:entropy} implies $p>0$."
        zh = r"由文献~\cite[猜想~0.4]{B}，\cref{main:entropy} 蕴涵 $p>0$。"
        standard_map(name, en, zh)
        for bad in (zh.replace("0.4", "0.5"), zh.replace("cref", "ref"),
                    r"由文献~\cite[猜想~0.4]{B}，$p>0$ 蕴涵 \cref{main:entropy}。"):
            with self.assertRaises(ValueError):
                standard_map(name, en, bad)

    def test_power_condition(self):
        from structure import standard_map
        name = "sections/scales.tex"
        en = r"Sum over $n\text{ a power of }2$."
        zh = r"对 $n\text{ 为 }2\text{ 的幂}$ 求和。"
        standard_map(name, en, zh)
        with self.assertRaises(ValueError):
            standard_map(name, en, zh.replace("的幂", "的倍数"))

    def test_dyadic_and_rays(self):
        from structure import standard_map
        name = "sections/geometry.tex"
        en = r"\[\sum_{n_0\le n<N}^{\rm dyadic}\int_{\rm two\ rays}G\,\dd\mu\]"
        zh = r"\[\sum_{n_0\le n<N}^{\text{二的幂}}\int_{\text{两条射线}}G\,\dd\mu\]"
        standard_map(name, en, zh)
        for bad in (zh.replace("二的幂", "二的倍数"), zh.replace("两条", "一条"),
                    zh.replace("n<N", "n>N")):
            with self.assertRaises(ValueError):
                standard_map(name, en, bad)

    def test_sweep(self):
        from structure import standard_map
        name = "figures/bridge-sweep.tex"
        en = r"\begin{tikzpicture}\node at (1,2) {forward $Q$-level};\end{tikzpicture}"
        zh = en.replace("forward $Q$-level", "正向 $Q$ 等值线")
        standard_map(name, en, zh)
        for bad in (zh.replace("正向", "反向"), zh.replace("(1,2)", "(2,1)")):
            with self.assertRaises(ValueError):
                standard_map(name, en, bad)


if __name__ == "__main__":
    unittest.main()
