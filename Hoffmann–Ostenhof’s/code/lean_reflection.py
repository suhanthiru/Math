"""Serialize integer reflection weights. Lean checks both signs and support."""
from pathlib import Path
from check_weights import read

t=read(Path('certificates/reflection.txt'))
s=['import Weights','','/- Serialized by code/lean_reflection.py. -/',
   'namespace Removable.Reflection','',
   'def weightsText : Array (Array (Array String)) := #[']
for n in range(13):
    groups=[]
    for a in range(5):
        rows=[]
        for b in range(7):
            q=t.get((n,(0,a,a+b)),{})
            txt=' '.join(f'{(i<<n)+m},{z}' for (i,m),z in sorted(q.items()))
            rows.append('"'+txt+'"')
        groups.append('#['+',\n      '.join(rows)+']')
    s.append('  #['+',\n    '.join(groups)+']'+(',' if n<12 else ''))
s+= [']','','end Removable.Reflection','']
Path('lean/ReflectionTable.lean').write_bytes('\n'.join(s).encode('ascii'))
