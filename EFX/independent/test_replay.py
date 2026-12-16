"""Adversarial and arithmetic checks for replay.py. No solver needed."""
from copy import deepcopy
from itertools import product
import json
from random import Random
import unittest

from replay import AXES, Cone, Invalid, coverage, read, verify
from extend_primal import verify as verify_extension


def example():
    # Four A and one B. If an agent among the first three prefers B, give
    # that agent B and a pair AA to the last. Otherwise give the last AB.
    a, b, aa, ab = [1,0,0], [0,1,0], [2,0,0], [1,1,0]
    tree = ["L", [a,a,a,ab]]
    for i in reversed(range(3)):
        bundles = [a,a,a,aa]
        bundles[i] = b
        tree = ["S", i, [-1,1,0], ["L", bundles], tree]
    return {"n": 4, "m": [4,1,0], "tree": tree}


class TestVerification(unittest.TestCase):
    def test_valid(self):
        self.assertEqual(verify(read(json.dumps(example()))), ((4,1,0), 4, 51, 3))
        empty = {"n": 4, "m": [0,0,0], "tree": ["L", [[0,0,0]] * 4]}
        self.assertEqual(verify(empty), ((0,0,0), 1, 0, 0))
        single = {"n": 4, "m": [1,0,0],
                  "tree": ["L", [[1,0,0]] + [[0,0,0]] * 3]}
        self.assertEqual(verify(single)[2], 3)

    def test_wrong_orientation_and_both_branches(self):
        for wrong in (0, 1):
            cert = example()
            cert["tree"][3+wrong] = deepcopy(cert["tree"][4-wrong])
            with self.assertRaisesRegex(Invalid, "not implied"):
                verify(cert)
        cert = example()
        cert["tree"][2] = [1,-1,0]
        with self.assertRaisesRegex(Invalid, "not implied"):
            verify(cert)

    def test_zero_valued_removal(self):
        # Nonnegative A with -A >= 0 forces A=0 on the first branch.
        # Removing A from AB leaves B, which can be worth more than A.
        cert = example()
        a = [1,0,0]
        cert["tree"] = ["S", 0, [-1,0,0], ["L", [a,a,a,[1,1,0]]], cert["tree"]]
        with self.assertRaisesRegex(Invalid, "agent 0"):
            verify(cert)

    def test_malformed(self):
        cert = example()
        for bad in ({"n": 4.0}, {"n": 3}, {"m": [4,1,True]}, {"m": [4,1,-1]},
                    {"m": [4,1]}, {"m": [3,1,0]}, {"ignored": 1}):
            with self.assertRaises(Invalid):
                verify(cert | bad)
        leaf = cert["tree"][3]
        for node in ([], None, ["?"], ["L"], ["L", []], leaf + [False],
                     ["L", [[-1,0,0], [3,1,0], [1,0,0], [1,0,0]]],
                     ["S", -1, [1,0,0], leaf, leaf], ["S", True, [1,0,0], leaf, leaf],
                     ["S", 0, [1,0,0], leaf], ["S", 0, [1,0,0.0], leaf, leaf]):
            with self.assertRaises(Invalid):
                verify(cert | {"tree": node})
        for text in ('{"n":4,"n":4}', '{"n":NaN}', '{"n":4.0}'):
            with self.assertRaises(Invalid):
                read(text)

    def test_precision_and_lower_dimensions(self):
        size = 10**120
        cone = Cone().child((-size, size-1, 0))
        self.assertTrue(cone.implies((-1,1,0)))
        self.assertFalse(cone.implies((-size+1, size-2, 0)))
        line = Cone().child((1,-1,0)).child((-1,1,0)).child((0,0,-1))
        self.assertTrue(line.implies((1,-1,-100)))
        self.assertFalse(line.implies((1,-2,-100)))
        zero = line.child((-1,0,0))
        self.assertTrue(zero.implies((-1,-1,-1)))

    def test_dual_vs_small_grid(self):
        # In three dimensions each extreme ray comes from a cross product
        # of two boundary normals, so here a nonnegative generator fits
        # in the 0..8 grid (2*2*2). Test membership by direct evaluation.
        random = Random(54)
        for _ in range(80):
            normals = AXES + tuple(tuple(random.randint(-2,2) for _ in range(3))
                                   for _ in range(random.randrange(6)))
            feasible = [(x,y,z) for x,y,z in product(range(9), repeat=3)
                        if all(a*x+b*y+c*z >= 0 for a,b,c in normals)]
            cone = Cone(normals)
            for _ in range(40):
                i,j,k = (random.randint(-3,3) for _ in range(3))
                self.assertEqual(cone.implies((i,j,k)),
                                 all(i*x+j*y+k*z >= 0 for x,y,z in feasible))

    def test_sweep(self):
        triples = sorted({tuple(sorted(t, reverse=True)) for t in product(range(1,17), repeat=3)
                          if sum(t) == 16})
        self.assertEqual(len(triples), 21)
        coverage(triples, 16)
        for bad in (triples[:-1], triples + triples[:1], triples + [(16,0,0)]):
            with self.assertRaises(Invalid):
                coverage(bad, 16)

    def test_extension(self):
        # Give B alone to the first agent who values B at least as highly
        # as A, and give every other agent AA. Else use AA,AA,A,AB.
        a, b, aa, ab = [1,0,0], [0,1,0], [2,0,0], [1,1,0]
        tree = ["L", [aa,aa,a,ab]]
        for i in reversed(range(4)):
            alloc = [aa]*4
            alloc[i] = b
            tree = ["S", i, [-1,1,0], ["L", alloc], tree]
        cert = {"n": 4, "m": [6,1,0], "tree": tree}
        self.assertEqual(verify_extension(cert, 3, 6), ((6,1,0), 5, 75, 4))
        self.assertEqual(verify_extension(cert, 4, 7), ((6,1,0), 5, 63, 4))
        # After adding A to each bundle, removing A from B+A requires
        # 3A >= B. The root ratio of four no longer guarantees this.
        with self.assertRaisesRegex(ValueError, "fails on"):
            verify_extension(cert, 4, 6)


if __name__ == "__main__":
    unittest.main()
