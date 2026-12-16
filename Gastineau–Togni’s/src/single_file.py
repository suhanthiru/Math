"""Assemble a standalone Lean 4 file from the modules used by Network.

Only the import lines are replaced. A section around each module keeps
its local notation, opened namespaces and compiler settings local.
"""
from pathlib import Path
from hashlib import sha256
import re

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT/'formal'
TARGET = ROOT/'dist'/'PackingProof.lean'
HEADER = """import Std

/-!
# A minimum fourth color class in subcubic graphs

Standalone version of the proof of Gastineau and Togni's Conjecture 1.
Run with Lean 4.24.0 using `lean PackingProof.lean`. No other libraries,
input data or generated files are required. The numbered comments show
the original file boundaries. The public theorems are at the end, in
Network.Subcubic. Search for the following declarations.

* Network/Subcubic.lean defines the input graph, the named exceptions,
  proper partial colorings, full endpoints and the minimum cost.
* Network/Line.lean states the walk condition in the original line graph.
* Network.lean gives the general theorems minimum_packing and
  characterization, the requested cubic theorem gastineau_togni
  and the refinements for prescribed colors, roots and bridges.

Generated from the modular project by src/single_file.py.
-/
"""


def assemble():
    done = {'Init', 'Std'}
    active = set()
    result = [HEADER]

    def visit(module):
        if module in done:
            return
        if module in active:
            raise ValueError('Cyclic import of '+module)
        active.add(module)
        name = module.replace('.', '/')+'.lean'
        body = []
        for line in (FORMAL/name).read_text(encoding='utf-8').splitlines():
            dep = re.fullmatch(r'import ([A-Za-z0-9_.]+)\s*', line)
            if dep:
                visit(dep[1])
            else:
                body.append(line)
        result.append(f'\n/- {len(result)}. {name} -/\nsection\n')
        result[-1] += '\n'.join(body).strip()+'\nend\n'
        done.add(module)
        active.remove(module)

    visit('Network')
    return ''.join(result).encode(), len(result)-1


def write():
    data, n = assemble()
    TARGET.parent.mkdir(exist_ok=True)
    TARGET.write_bytes(data)
    print(n,'Lean modules,',len(data),'bytes')
    print(sha256(data).hexdigest(),TARGET.name)


if __name__ == '__main__':
    write()
