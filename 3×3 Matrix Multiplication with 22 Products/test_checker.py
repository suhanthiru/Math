"""Exact controls for checker.py. Run with python -m unittest -v test_checker."""

import ast
import json
from fractions import Fraction
from pathlib import Path
import unittest

from checker import check


class Controls(unittest.TestCase):
    def setUp(self):
        self.terms = json.loads(Path(__file__).with_name("laderman.json").read_text())

    def test_laderman(self):
        self.assertEqual(len(self.terms), 23)
        for modulus in (None, 2, 3, 4, 5):
            self.assertEqual(check(self.terms, modulus), {})

    def test_lean_witness_matches_json(self):
        src = Path(__file__).with_name("Laderman.lean").read_text(encoding="utf-8")
        data = src.split("def laderman : List Term := ", 1)[1].split("\n\n", 1)[0]
        self.assertEqual([list(t) for t in ast.literal_eval(data)], self.terms)

    def test_perturbation(self):
        # M23 = A33 B33 -> C33. Change the coefficient of A33 from 1 to 2.
        self.terms[22][0][8] += 1
        for modulus in (None, 2, 3):
            self.assertEqual(check(self.terms, modulus), {(8, 8, 8): 1})

    def test_no_rounding(self):
        d = 10 ** 200
        self.terms[22][0][8] = f"{d + 1}/{d}"
        self.assertEqual(check(self.terms), {(8, 8, 8): Fraction(1, d)})

    def test_rational_rescaling(self):
        self.terms[22][0][8] = "-3/2"
        self.terms[22][1][8] = Fraction(-2, 3)
        self.assertEqual(check(self.terms), {})
        self.assertEqual(check(self.terms, 5), {})
        for modulus in (2, 3, 4):
            with self.assertRaises(ValueError):
                check(self.terms, modulus)

    def test_modular_pass_is_not_rational_equality(self):
        self.terms[22][0][8] = 3
        self.assertEqual(check(self.terms, 2), {})
        self.assertEqual(check(self.terms), {(8, 8, 8): 2})

    def test_target_support(self):
        expected = {(3*i+j, 3*j+k, 3*i+k): -1
                    for i in range(3) for j in range(3) for k in range(3)}
        self.assertEqual(check([]), expected)
        # Dense all-ones term must fail on the 702 off-target coordinates.
        residuals = check([[[1] * 9] * 3])
        self.assertEqual(len(residuals), 702)
        self.assertTrue(set(expected).isdisjoint(residuals))

    def test_invalid_inputs(self):
        for data in (None, [1], [[[0] * 9] * 2], [[[0] * 8] * 3]):
            with self.assertRaises(ValueError):
                check(data)
        for x in (1.0, False, "1/0", None):
            self.terms[22][0][8] = x
            with self.assertRaises((ValueError, ZeroDivisionError)):
                check(self.terms)
        for modulus in (1, 2.0, False):
            with self.assertRaises(ValueError):
                check([], modulus)


if __name__ == "__main__":
    unittest.main()
