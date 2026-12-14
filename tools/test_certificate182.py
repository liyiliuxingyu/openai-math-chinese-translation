"""Exercise the saved-table parser without reporting a C++ run."""
import unittest

from certificate182 import bindings, compare


class OutputCheck(unittest.TestCase):
    def setUp(self):
        _, self.labels = bindings()
        self.log = []
        for title, pairs in self.labels.items():
            self.log.extend([title, repr(pairs)])
        self.log.extend(["OK", "TIMING full certificate 173.972 seconds"])

    def test_saved_values(self):
        compare(self.log, self.labels)

    def test_shifted_endpoint(self):
        self.log[1] = self.log[1].replace("-67300312", "-67300311")
        with self.assertRaises(ValueError):
            compare(self.log, self.labels)

    def test_missing_or_duplicate_output(self):
        for bad in [self.log[:-1], self.log[2:], self.log[:2] + self.log]:
            with self.assertRaises(ValueError):
                compare(bad, self.labels)

    def test_terminal_sequence(self):
        for tail in (["OK"], ["OK", "OK", self.log[-1]], self.log[-2:][::-1],
                     ["OK", "TIMING inside_hess 174 seconds"], self.log[-2:] + ["error"]):
            with self.assertRaises(ValueError):
                compare(self.log[:-2] + tail, self.labels)
