"""离线回归测试。"""
import json
import unittest

import sources_dec31 as scan


class SourceTests(unittest.TestCase):
    def setUp(self):
        self.r = json.loads(scan.REPORT.read_bytes())
        self.data = json.loads(scan.MAP.read_bytes())
        self.rows = scan.catalogue(821)

    def check_bad(self):
        with self.assertRaises(ValueError):
            scan.validate(self.r, self.data, self.rows)

    def test_original(self):
        files = scan.validate(self.r, self.data, self.rows)
        self.assertEqual(len(files), 291)

    def test_guide_not_counted(self):
        self.r['guide']['counted'] = True
        self.check_bad()

    def test_supplement(self):
        self.r['companion']['parent'] = 817
        self.check_bad()

    def test_missing_input(self):
        self.data['papers'][0]['tex'].popitem()
        self.check_bad()

    def test_edition_duplicate(self):
        a, b = self.r['added_manuscripts'][:2]
        b['main_blob'] = a['main_blob']
        self.check_bad()

    def test_page_count(self):
        self.r['added_manuscripts'][3]['pdf_pages'] -= 1
        self.check_bad()

    def test_position_outside(self):
        loc = self.data['papers'][804 - 765]
        loc['tex'][loc['main']]['positions']['abstract'] = [0]
        self.check_bad()

    def test_order(self):
        self.r['priority'].reverse()
        self.check_bad()

    def test_url_pin(self):
        self.rows[804-1][5] = self.rows[804-1][5].replace(scan.PIN, 'main')
        self.check_bad()

    def test_lean_inventory(self):
        delta = json.loads(scan.DELTA.read_bytes())
        delta['added_paths_sha256'] = '0' * 64
        with self.assertRaises(ValueError):
            scan.lean_paths(delta)


if __name__ == '__main__':
    unittest.main()
