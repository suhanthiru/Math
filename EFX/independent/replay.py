"""Independent four-agent EFX0 certificate checker. Python standard library only.

Reads Atashbar's three-type JSON tree format, either raw or gzip compressed.
All proof calculations use exact unbounded integers. No solver or generator is
invoked. See README.md for the argument and command examples.
"""
import argparse
from functools import lru_cache
import gc
import gzip
import hashlib
import itertools
import json
from pathlib import Path
from time import perf_counter


class Invalid(ValueError):
    """Rejected input or an undischarged proof obligation."""


AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def neg(v):
    return (-v[0], -v[1], -v[2])


def cross(a, b):
    x, y, z = a
    r, s, t = b
    return (y*t-z*s, z*r-x*t, x*s-y*r)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


@lru_cache(maxsize=65536)
def inverse(a, b, c):
    """Rows of the inverse of a basis, scaled by |det| (Cramer's rule)."""
    u = cross(b, c)
    det = dot(a, u)
    if det > 0:
        return u, cross(c, a), cross(a, b)
    if det < 0:
        return neg(u), cross(a, c), cross(b, a)
    return None


class Cone:
    """Intersection of closed half-spaces normal . v >= 0 for a single row."""

    __slots__ = ("normals", "children", "proved")

    def __init__(self, normals=AXES):
        self.normals = normals
        self.children = {}
        self.proved = set(normals)

    def child(self, normal):
        if normal not in self.children:
            self.children[normal] = Cone((normal,) + self.normals)
        return self.children[normal]

    def implies(self, target):
        if target in self.proved:
            return True
        for triple_ in itertools.combinations(self.normals, 3):
            rows = inverse(*triple_)
            if rows is None:
                continue
            a, b, c = rows
            if dot(a, target) >= 0 and dot(b, target) >= 0 and dot(c, target) >= 0:
                self.proved.add(target)
                return True
        return False


def triple(x):
    if (type(x) is not list or len(x) != 3 or type(x[0]) is not int
            or type(x[1]) is not int or type(x[2]) is not int):
        raise Invalid("expected a triple of integers")
    return tuple(x)


def obligations(bundles, m):
    if tuple(map(sum, zip(*bundles))) != m or any(min(b) < 0 for b in bundles):
        raise Invalid(f"not an allocation of {m}: {bundles}")
    checks = []
    count = 0
    for i, own in enumerate(bundles):
        row = set()
        for j, other in enumerate(bundles):
            if i == j:
                continue
            d = [x-y for x, y in zip(own, other)]
            for k in range(3):
                if other[k] > 0:
                    count += 1
                    d[k] += 1
                    # Nonnegative normals follow from the coordinate axes.
                    if min(d) < 0:
                        row.add(tuple(d))
                    d[k] -= 1
        checks.append(tuple(row))
    return checks, count


def verify(cert):
    if type(cert) is not dict or cert.keys() != {"n", "m", "tree"}:
        raise Invalid("expected one n, m, tree object")
    if type(cert["n"]) is not int or cert["n"] != 4:
        raise Invalid("expected exactly four agents")
    m = triple(cert["m"])
    if min(m) < 0:
        raise Invalid("negative multiplicity")
    allocation_cache = {}
    # A Cone is immutable as a set. Its caches depend only on its own normals.
    cones = [Cone()] * 4
    leaves = conditions = depth = 0

    def visit(node, level):
        nonlocal leaves, conditions, depth
        if type(node) is not list or not node:
            raise Invalid("expected a tree node")
        if node[0] == "S" and len(node) == 5:
            _, i, d, ge, le = node
            if type(i) is not int or not 0 <= i < 4:
                raise Invalid(f"invalid agent {i!r}")
            normal = triple(d)
            previous = cones[i]
            cones[i] = previous.child(normal)
            visit(ge, level + 1)
            cones[i] = previous.child(neg(normal))
            visit(le, level + 1)
            cones[i] = previous
        elif node[0] == "L" and len(node) == 2:
            raw = node[1]
            if type(raw) is not list or len(raw) != 4:
                raise Invalid("expected four bundles")
            bundles = tuple(map(triple, raw))
            if bundles not in allocation_cache:
                allocation_cache[bundles] = obligations(bundles, m)
            checks, count = allocation_cache[bundles]
            leaves += 1
            conditions += count
            depth = max(depth, level)
            for i, row in enumerate(checks):
                for target in row:
                    if not cones[i].implies(target):
                        raise Invalid(
                            f"leaf {leaves}, bundles {bundles}, agent {i}: "
                            f"{target} not implied by {cones[i].normals}"
                        )
        else:
            raise Invalid("unknown node tag or wrong arity")

    visit(cert["tree"], 0)
    del visit  # break the recursive closure's cycle promptly between files
    return m, leaves, conditions, depth


def unique_object(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise Invalid("duplicate JSON key")
    return obj


def reject_number(value):
    raise Invalid(f"not an integer: {value}")


def read(data):
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=reject_number, parse_float=reject_number)


def check_file(path):
    start = perf_counter()
    with (gzip.open if path.suffix == ".gz" else open)(path, "rb") as f:
        data = f.read()
    digest = hashlib.sha256(data).hexdigest()
    # JSON arrays and the normal cache form acyclic trees. Avoid scanning
    # millions of lists for cycles during this single certificate check.
    enabled = gc.isenabled()
    gc.disable()
    try:
        m, leaves, conditions, depth = verify(read(data))
    finally:
        if enabled:
            gc.enable()
    return m, leaves, conditions, depth, digest, round(perf_counter() - start, 3)


def coverage(actual, total):
    """All partitions into three positive counts, in nonincreasing order."""
    expected = {(a, b, total-a-b) for a in range(1, total)
                for b in range(1, a+1) if 1 <= total-a-b <= b}
    seen = set(actual)
    if not expected or seen != expected or len(actual) != len(seen):
        raise Invalid(f"missing {sorted(expected-seen)}, unexpected {sorted(seen-expected)}, "
                      f"duplicates {len(actual)-len(seen)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path,
                        help="JSON or JSON.gz files (directories select *.json.gz)")
    parser.add_argument("--total", type=int, help="require exactly one of each sorted positive triple")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    files = [p for source in args.paths for p in
             (sorted(source.glob("*.json.gz")) if source.is_dir() else [source])]
    if not files or args.jobs < 1:
        parser.error("need at least one certificate and a positive number of jobs")
    print("file\tm\tleaves\tconditions\tdepth\tsha256_decompressed\tseconds", flush=True)
    if args.jobs == 1:
        results = map(check_file, files)
    else:
        from concurrent.futures import ProcessPoolExecutor
        pool = ProcessPoolExecutor(args.jobs)
        results = pool.map(check_file, files)
    triples = []
    nleaves = nchecks = 0
    for path, result in zip(files, results, strict=True):
        print(path, *result, sep="\t", flush=True)
        triples.append(result[0])
        nleaves += result[1]
        nchecks += result[2]
    if args.jobs > 1:
        pool.shutdown()
    if args.total is not None:
        coverage(triples, args.total)
    print(f"PASS {len(files)} certificates, {nleaves} leaves, {nchecks} type-removal conditions"
          + (f", all positive partitions of {args.total}" if args.total is not None else ""))


if __name__ == "__main__":
    main()
