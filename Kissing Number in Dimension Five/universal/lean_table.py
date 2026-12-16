"""Compare Tomar's v3 Lean table source declarations to exactly checked files."""
import hashlib
import io
import re
import tarfile
from zones import HERE, read_data, require


def lean_sources():
    raw = (HERE/'lean_prefix.bin').read_bytes()
    require(hashlib.sha256(raw).hexdigest()=='19d14cf07ad3dedcd7add218b292eeb8876d930d17dca903422ea2f24004118c','local Lean prefix')
    wanted = {'Cos13Core/Cfg543.lean','Cos13Core/ZonalData5x14.lean',
              'Cos13Core/Comb.lean','Cos13Core/Zonal.lean','Cos13/Statement.lean',
              'Cos13/V2/Statement.lean'}
    out = {}
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r|gz') as src:
        for member in src:
            key = member.name.removeprefix('cos13-lean/')
            if key in wanted:
                out[key] = src.extractfile(member).read().decode('utf-8')
            if set(out)==wanted:
                break
    require(set(out)==wanted,'Lean sources')
    return out


def compare():
    src = lean_sources()
    require('def cfg543 : Cfg := ⟨14, 20, zonalTable5x14⟩' in src['Cos13Core/Cfg543.lean'],'family')
    actual = src['Cos13Core/ZonalData5x14.lean']
    # Reconstruct the declarations, including every key and coefficient.
    body = re.sub(r'/-[^\n]*?-/\n','',actual[actual.index('def zf_'):])
    poly = read_data(14)
    table = []
    decls = []
    for key,p in sorted(poly.items()):
        name = 'zf_'+'_'.join(map(str,key))
        terms = ',\n'.join(f'  ⟨{list(e)}, {v.numerator}, {v.denominator}⟩' for e,v in p.items())
        decls.append(f'def {name} : List ZTerm := [\n{terms}\n]\n\n')
        table.append(f'  ({key}, Z5x14.{name})')
    expected = (''.join(decls)+'end Cos13.Z5x14\n\nnamespace Cos13\n\n'
                'def zonalTable5x14 : List ((Nat × Nat × Nat × Nat) × List ZTerm) := [\n'
                + ',\n'.join(table)+'\n]\n\nend Cos13\n')
    require(expected==body,'Lean declarations')
    print('PASS cfg543,',len(table),'Lean table keys,',sum(map(len,poly.values())),'terms exactly matched')


if __name__=='__main__':
    compare()
