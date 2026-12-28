"""检查缺号、重排、错误归档，防止把未译稿计入统计或合订本。"""
import unittest
import binding


def plan_for(ids, nxt, gaps=()):
    return dict(papers=[dict(index=i) for i in ids], deferred_indices=list(gaps),
                completed_count=112+len(ids), current_total=120,
                current_remaining=8-len(ids), next_index=nxt)


class IssueNumbers(unittest.TestCase):
    def test_previous(self):
        p = plan_for([113, 114], 115)
        del p["deferred_indices"]
        ids = binding.numbering(p)
        self.assertEqual(binding.stem(ids), "OpenAI-math-001-114-zh")
        self.assertEqual(binding.title(ids), "OpenAI math 中文全译 · 第 001 至 114 篇")

    def test_gap(self):
        p = plan_for([113, 116, 118, 119], 120, [114, 115, 117])
        ids = binding.numbering(p)
        self.assertEqual(binding.stem(ids), "OpenAI-math-001-113_116_118-119-zh")
        self.assertEqual(binding.title(ids), "OpenAI math 中文全译 · 第 001–113、116、118–119 篇（共 116 篇）")
        self.assertEqual(binding.ranges(ids[112:]), "113、116、118–119")

    def test_reject(self):
        for p in (plan_for([113],115), plan_for([114,113],115), plan_for([113,113],115),
                  plan_for([113,114],115,[114]), plan_for([113],114,[114]),
                  plan_for([113],114,[121]), plan_for([113],115,[114,114]),
                  plan_for([113],116,[115,114]), plan_for([113],114,[112]),
                  dict(plan_for([113,115],116,[114]),completed_count=115,current_remaining=5)):
            with self.subTest(p=p), self.assertRaises(ValueError):
                binding.numbering(p)

    def test_priority(self):
        batch = [{"before": 114, "order": [120, 118]}]
        p = dict(plan_for([113, 120, 118], 114, [115]), priority_batches=batch)
        ids = binding.numbering(p)
        self.assertEqual(ids[112:], [113, 120, 118])
        self.assertEqual(binding.schedule(p)[3:], [114, 116, 117, 119])
        self.assertEqual(binding.stem(ids), "OpenAI-math-001-113_118_120-zh")
        self.assertEqual(binding.title(ids), "OpenAI math 中文全译 · 第 001–113、118、120 篇（共 115 篇）")
        p = dict(plan_for([113, 120, 118, 114, 115, 116, 117, 119], 121), priority_batches=batch)
        self.assertEqual(binding.stem(binding.numbering(p)), "OpenAI-math-001-120-zh")

    def test_bad_priority(self):
        p = plan_for([113], 120, [115])
        for batches in (None, [{}], [{"before": 114, "order": [120]}] * 2,
                        [{"before": 115, "order": [120]}],
                        *([{"before": 114, "order": order}] for order in
                          ([], [120,120], [120,115], [120,113], [120,114], [120,121], [120,118.0]))):
            with self.subTest(batches=batches), self.assertRaises(ValueError):
                binding.numbering(dict(p, priority_batches=batches))
        for ids, nxt in [([113,118],120), ([113,120],114), ([113,120,118,116],114)]:
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                binding.numbering(dict(plan_for(ids,nxt,[115]),
                                       priority_batches=[{"before": 114, "order": [120,118]}]))

    def test_report(self):
        p = plan_for([113,115],116,[114])
        rows = []
        for page, row in enumerate(p["papers"], 1):
            row.update(bookmark="稿件",pdf_sha256=str(page),first=page,last=page)
            rows.append(dict(index=row["index"],title="稿件",sha256=str(page),first=page,last=page))
        binding.check_rows(p, {"appended":rows})
        for bad in (rows[::-1],rows[:1],rows+[rows[-1]]):
            with self.assertRaises(ValueError):
                binding.check_rows(p, {"appended":bad})
        for key in rows[-1]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                binding.check_rows(p, {"appended":[rows[0],dict(rows[-1],**{key:None})]})


if __name__ == "__main__":
    unittest.main()

