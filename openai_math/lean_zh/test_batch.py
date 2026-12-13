"""不依赖网络和外部仓库的批次回归测试。"""
import unittest
from batch import render
from inventory import by_directory
from verify import NOTICE


class BatchTests(unittest.TestCase):
    def render_one(self, en, zh="", reason="", keep=""):
        row = dict(line=3, en=en, zh=zh, keep=keep, reason=reason)
        file = dict(path="A.lean", comments=[row], blob="example")
        text = f"import A\n\n/-- {en} -/\ndef a := 1\n"
        return render(file, text)

    def test_preservation(self):
        raw, data = self.render_one("Value of `a`", "`a` 的值")
        self.assertEqual(data["counts"], {"translated": 1})
        self.assertEqual(raw.decode(), f"import A\n{NOTICE}\n/-- `a` 的值 -/\ndef a := 1\n")

    def test_prose_needs_translation(self):
        for zh, why in [("", ""), ("", "纯公式"), ("-//- 嵌套", ""), ("中文\n注释", "")]:
            with self.assertRaises(ValueError):
                self.render_one("A real number", zh, why)

    def test_no_new_declaration(self):
        with self.assertRaises(ValueError):
            self.render_one("A value", "值 -/ def b := 2 /-")

    def test_notation(self):
        raw, data = self.render_one("`x = y`", reason="纯公式")
        self.assertNotIn(NOTICE, raw.decode())
        self.assertEqual(data["counts"], {"notation": 1})

    def test_report(self):
        rows = [("OAI/A/M.lean", "已译", 3), ("OAI/A/N.lean", "无注释", 0),
                ("OAI/B/P.lean", "待处理", None), ("OAI.lean", "仅含保留内容", 0)]
        report = by_directory(rows)
        self.assertIn("| **合计** | 4 | 3 | 1 | 1 | 1 | 3 | 1 |", report)
        self.assertIn("[OAI/A](lean/OAI/A)", report)
        self.assertNotIn("](lean/OAI/B)", report)


if __name__ == "__main__":
    unittest.main()
