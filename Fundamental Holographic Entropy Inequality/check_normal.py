"""Compare the two printed sums directly to Lean and the Python verifier."""
import re
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_lean import compare_supports
from verify_t8 import L, R

compare_supports()
tex = (Path(__file__).parent / "paper/normal.tex").read_text(encoding="utf8")
left, right = tex.split("L_8={}&")[1].split("R_8={}&")
for side, entries in [(left.split(",")[0], L), (right.split(".")[0], R)]:
    terms = re.sub(r"[\s\\&]", "", side).split("+")
    pairs = []
    for term in terms:
        weight, region = re.fullmatch(r"(\d*)([A-H]+)", term).groups()
        pairs.append((region, int(weight or 1)))
    if sorted(pairs) != sorted(entries):
        raise ValueError("Printed normal does not match: " + str(pairs))
    print(len(pairs), "supports, weight", sum(w for _, w in pairs))

