import unittest

from lean_comments import mask, scan
from verify import compare, strip_notice, NOTICE


class CommentTests(unittest.TestCase):
    def test_literals(self):
        code = 'def x′ := "-- /-! -/ \\" --" \n#check «a--b»\n'
        self.assertEqual(mask(code), code)
        self.assertEqual(mask("def x' := '-' -- text\n"), "def x' := '-' --\n")

    def test_raw(self):
        literal = 'def s := r##"inside "# -- /- block -"##'
        self.assertEqual(mask(literal + ' -- after'), literal + ' --')
        with self.assertRaises(ValueError):
            mask('def s := r##"unfinished"#')

    def test_nested(self):
        line = "/-! x /- y -/ z -/\n/-- a\nb -/\n-- c\n"
        self.assertEqual(mask(line), "/-!-/\n/--\n-/\n--\n")
        self.assertEqual(len(list(scan(line))), 3)
        with self.assertRaises(ValueError):
            mask("/- x /- y -/")

    def test_code_and_formula(self):
        src = "/-- A $x$ -/\ndef x := 1\n"
        dest = "/-- 量 $x$ -/\ndef x := 1\n"
        self.assertEqual(compare(src, dest, "x"), 1)
        for bad in [dest.replace("1", "2"), dest.replace("$x$", "$y$"),
                    dest.replace("量", "量\n"), dest.replace("/--", "/-!")]:
            with self.assertRaises(ValueError):
                compare(src, bad, "x")

    def test_compact_file(self):
        line = "import A\n" + NOTICE + " -- 中文\n"
        self.assertEqual(strip_notice(line, True), "import A\n-- 中文\n")

    def test_copyright(self):
        header = "/- Copyright 2026 A. Released under Apache 2.0 license. -/"
        with self.assertRaises(ValueError):
            compare(header, header.replace("A.", "甲。"), "x")

    def test_leading_blank(self):
        self.assertEqual(strip_notice(NOTICE + "\nimport A", True), "\nimport A")

    def test_notice(self):
        self.assertEqual(strip_notice("module\n" + NOTICE + "\nimport A", True),
                         "module\n\nimport A")
        with self.assertRaises(ValueError):
            strip_notice("module " + NOTICE, True)


if __name__ == "__main__":
    unittest.main()
