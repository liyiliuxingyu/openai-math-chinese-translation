"""Regression tests for the one-file, unfinished manuscript path."""
import hashlib
import unittest
from check import prefix_continuation


class PrefixTests(unittest.TestCase):
    def setUp(self):
        self.original = ("\\begin{abstract}\n$x+1$\\end{abstract}\n\n"
                         "\\section{Next}\\label{s}\n")
        self.prefix = ("\\begin{abstract}\n中文 $x+1$\\end{abstract}\n"
                       "% END OF TRANSLATED PREFIX\n\\end{document}\n")
        self.spec = dict(index=759, pending=["main.tex"], through_line=2, next_line=4,
                         math_count=1, prefix_sha256=hashlib.sha256(self.prefix.encode()).hexdigest())

    def test_tail_attached_once(self):
        trial = prefix_continuation(self.original, self.prefix, self.spec)
        self.assertEqual(trial, self.prefix.split("% END")[0] + "\n" + self.original.splitlines(True)[-1])

    def test_only_temporary_english_tail_changes_alignment(self):
        definition = "Write $L_G^0=\\operatorname{Hom}_K(U,V)$.\n"
        trial = prefix_continuation(self.original + definition, self.prefix, dict(self.spec, index=762))
        self.assertEqual(trial, self.prefix.split("% END")[0] + "\n\\par\\raggedright\n"
                         + self.original.splitlines(True)[-1] + definition)

    def test_no_alignment_override_after_lie_quotient(self):
        formula = r"$L_G^0=\operatorname{Hom}_K(U,V)$"
        prefix = self.prefix.replace("$x+1$", formula)
        spec = dict(self.spec, index=762, prefix_sha256=hashlib.sha256(prefix.encode()).hexdigest())
        trial = prefix_continuation(self.original.replace("$x+1$", formula), prefix, spec)
        self.assertEqual(trial, prefix.split("% END")[0] + "\n" + self.original.splitlines(True)[-1])

    def test_column_labels_still_check_sign_and_direction(self):
        original = self.original.replace("x+1", r"U\xrightarrow{\text{global column}}V+1")
        prefix = self.prefix.replace("x+1", r"U\xrightarrow{\text{整体列}}V+1")

        def join(s):
            return prefix_continuation(original, s, dict(self.spec, index=762,
                                       prefix_sha256=hashlib.sha256(s.encode()).hexdigest()))

        self.assertIn("整体列", join(prefix))
        for edited in (prefix.replace("+1", "-1"), prefix.replace("xrightarrow", "xleftarrow"),
                       prefix.replace("整体列", "整列"), prefix.replace(r"U\x", r"V\x").replace("V+1", "U+1")):
            with self.subTest(edited=edited), self.assertRaisesRegex(ValueError, "公式"):
                join(edited)

    def test_periods_normalizes_words_but_preserves_sign_and_order(self):
        original = self.original.replace("x+1", r"i\xrightarrow{\ \text{same disk}\ }i'+1")
        prefix = self.prefix.replace("x+1", r"i\xrightarrow{\ \text{同一圆盘}\ }i'+1")
        def join(s):
            return prefix_continuation(original, s, dict(self.spec, index=760,
                                       prefix_sha256=hashlib.sha256(s.encode()).hexdigest()))
        self.assertIn("同一圆盘", join(prefix))
        for edited in (prefix.replace("+1", "-1"), prefix.replace("i'+", "i+"),
                       prefix.replace("同一圆盘", "其他圆盘")):
            with self.subTest(edited=edited), self.assertRaisesRegex(ValueError, "公式"):
                join(edited)

    def test_untranslated_lines_cannot_disappear(self):
        with self.assertRaisesRegex(ValueError, "缺行"):
            prefix_continuation(self.original.replace("\n\n", "\nOne more line\n"),
                                self.prefix, self.spec)
        with self.assertRaisesRegex(ValueError, "缺行"):
            prefix_continuation(self.original, self.prefix, dict(self.spec, next_line=2))

    def test_changed_math_or_labels_with_current_digest(self):
        for modified in (self.prefix.replace("+1", "-1"),
                         self.prefix.replace("中文", r"中文\label{changed}"),
                         self.prefix.replace("中文", r"中文\cite{other}"),
                         self.prefix.replace("END OF", "END")):
            with self.subTest(modified=modified), self.assertRaises(ValueError):
                prefix_continuation(self.original, modified, dict(self.spec,
                                    prefix_sha256=hashlib.sha256(modified.encode()).hexdigest()))


if __name__ == "__main__":
    unittest.main()
