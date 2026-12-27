"""回归检查本次目录增量和旧稿修订关系。"""
import json
import unittest

from sources_dec25 import ROOT, REPORT, MAP, validate


class DecemberCatalogue(unittest.TestCase):
    def setUp(self):
        self.review = json.loads(REPORT.read_bytes())
        self.previous = json.loads((ROOT / self.review['previous_review']).read_bytes())['added_manuscripts'][0]
        self.papers = ([self.review['revised_manuscripts'][0]['current']] +
                       self.review['added_manuscripts'])
        self.maps = json.loads(MAP.read_bytes())

    def check(self):
        validate(self.review, self.previous, self.papers, self.maps)

    def test_snapshot(self):
        self.check()
        self.assertEqual(2478, sum(p['pdf_pages'] for p in self.papers[1:]))
        self.assertEqual([606, 606], [self.previous['pdf_pages'], self.papers[0]['pdf_pages']])

    def test_same_path_different_version(self):
        self.papers[0]['pdf_blob'] = self.previous['pdf_blob']
        with self.assertRaises(ValueError):
            self.check()

    def test_silent_renumbering(self):
        self.papers[1], self.papers[2] = self.papers[2], self.papers[1]
        with self.assertRaises(ValueError):
            self.check()

    def test_duplicate_source(self):
        self.papers[4]['source_tree'] = self.papers[5]['source_tree']
        with self.assertRaises(ValueError):
            self.check()

    def test_inline_contents(self):
        item, = [m for m in self.maps if m['index'] == 762]
        item['contents'] = []
        with self.assertRaises(ValueError):
            self.check()

    def test_figure_not_in_body(self):
        self.maps[3]['figures'][0][1] = self.maps[3]['bibliography'][1]
        with self.assertRaises(ValueError):
            self.check()

    def test_misplaced_bibliography(self):
        self.maps[7]['bibitems'][-1] = self.maps[7]['bibliography'][1]
        with self.assertRaises(ValueError):
            self.check()


if __name__ == '__main__':
    unittest.main()
