import unittest

from lean_comments import mask, scan
from verify import compare, strip_notice, NOTICE


class CommentTests(unittest.TestCase):
    def test_literals(self):
        code = 'def x′ := "-- /-! -/ \\" --" \n#check «a--b»\n'
        self.assertEqual(mask(code), code)
        self.assertEqual(mask("def x' := '-' -- text\n"), "def x' := '-' --\n")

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

    def test_notice(self):
        self.assertEqual(strip_notice("module\n" + NOTICE + "\nimport A", True),
                         "module\n\nimport A")
        with self.assertRaises(ValueError):
            strip_notice("module " + NOTICE, True)


if __name__ == "__main__":
    unittest.main()
