"""Assemble only the paper, verification sources, needed inputs, and evidence."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZIP_STORED

ROOT=Path(__file__).resolve().parent
FILES="""
README.md draft.md note.pdf note.typ render_note.py literature.md verification.md
neighborhood.md requirements.txt replay.py test_witness.py singleton.py pair_example.py
check_three.py check_four.py check_neighbor.py extend.py combine.py
pairs.py pair_product.py audit_pair.py gap.py audit_gap.py build_kit.py
three.log four.log neighbor.log combined.log pair_product.log gap.log
audit_pair.log audit_gap.log replay.log
four.json neighbor.json extension.json combined.json pair_product.json gap.json
release_ep3/LICENSE release_ep3/ep3core.py release_ep3/verify_perd.py
release_ep3/certs/ep3_perd_d3.pkl.xz release_k4/LICENSE
release_k4/certs/cert_k4_d3_t2489_5000.pkl.xz
release_k4/certs/cert_k4_d3_t4979_10000.pkl.xz
""".split()


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for log,expected in [('audit_pair.log','PAIR AUDIT PASS'),
                         ('audit_gap.log','GAP AUDIT PASS'),
                         ('gap.log','PAIR GAP PASS'),
                         ('replay.log','ALL PRIMARY CHECKS PASS')]:
        assert expected in (ROOT/log).read_text(encoding='utf8')
    target=ROOT/'werner-verification.zip'
    lines=[]
    with ZipFile(target,'w',compression=ZIP_DEFLATED,compresslevel=8) as out:
        for name in sorted(FILES):
            z=(ROOT/name).read_bytes()
            out.writestr(name,z,compress_type=ZIP_STORED if name.endswith('.xz') else ZIP_DEFLATED)
            lines.append(sha256(z).hexdigest()+'  '+name)
        out.writestr('SHA256SUMS.txt','\n'.join(lines)+'\n')
    with ZipFile(target) as check:
        assert check.testzip() is None
        assert len(check.namelist())==len(set(FILES))+1
        for line in check.read('SHA256SUMS.txt').decode().splitlines():
            h,n=line.split('  ',1)
            assert sha256(check.read(n)).hexdigest()==h
    digest=sha256(target.read_bytes()).hexdigest()
    (ROOT/'werner-verification.sha256').write_text(digest+'  '+target.name+'\n',encoding='ascii')
    print(len(FILES),'files plus manifest,',target.stat().st_size,'bytes, SHA-256',digest)


if __name__=='__main__':
    main()
