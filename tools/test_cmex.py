"""Checks for the two math extension encodings used by the Chinese editions."""
import unittest

from cmex import LM_NAMES, VALUES, lm_subset, stream


class MathExtensionTests(unittest.TestCase):
    def test_full_builtin_map(self):
        data = stream()
        self.assertEqual(data.count(b"64 beginbfchar"), 2)
        self.assertIn(b"/CMEX10-UCS", data)
        self.assertIn(b"<00> <0028>", data)
        self.assertIn(b"<7F> <21D3>", data)

    def test_sparse_paper_subset(self):
        used = lm_subset("[0/parenleftbig/parenrightbig 8 /braceleftbig 10/angbracketleftbig]",
                         0, 10, [458, 458, 0, 0, 0, 0, 0, 0, 583, 0, 472])
        data = stream(used)
        self.assertEqual(used, [0, 1, 8, 10])
        self.assertIn(b"4 beginbfchar", data)
        self.assertIn(b"/LMEX10-UCS", data)
        self.assertIn(b"<08> <007B>", data)
        self.assertIn(b"<0A> <27E8>", data)
        self.assertNotIn(b"<09>", data)

    def test_display_operators(self):
        self.assertEqual(len(LM_NAMES), 128)
        self.assertEqual(len(set(LM_NAMES)), 128)
        positions = [LM_NAMES.index(name) for name in
                     ("summationdisplay", "productdisplay", "integraldisplay",
                      "uniondisplay", "intersectiondisplay", "radicalbig")]
        self.assertEqual([VALUES[i] for i in positions],
                         ["2211", "220F", "222B", "22C3", "22C2", "221A"])
        whole = "[0/" + "/".join(LM_NAMES) + "]"
        self.assertEqual(lm_subset(whole, 0, 127, [1]*128), list(range(128)))

    def test_invalid_subset(self):
        for s in ("[]", "[0]", "[0 1/parenrightbig]", "[0/parenleftbig 1]",
                  "[0/parenrightbig/parenleftbig]", "[0/parenleftbig]",
                  "[0/parenleftbig 0/parenleftbig 1/parenrightbig]",
                  "[0/parenleftbig/parenrightbig1]", "[/parenleftbig/parenrightbig]"):
            with self.subTest(s=s), self.assertRaises(ValueError):
                lm_subset(s, 0, 1, [1, 1])
        with self.assertRaises(ValueError):
            lm_subset("[0/parenleftbig]", 0, 128, [1]*129)


if __name__ == "__main__":
    unittest.main()
