"""Create a portable verified zip of the research files. Exclude caches and installed libraries."""
from pathlib import Path
from hashlib import file_digest
from zipfile import ZipFile, ZIP_DEFLATED, ZIP_STORED
import re

ROOT = Path(__file__).resolve().parent
PAGES = ['README.md','report.md','methods.md','proof.md','plan.md',
         'followup.md','validation_plan.md','verification.md','requirements.txt']
SCRIPTS = ['experiment','controls','reduced','validation','summarize','decompose',
           'figures','print_note','test_experiment','test_reduced','crosscheck',
           'verify','check_results','momentum','reproduce','bundle','compare_rebuild']
PATTERNS = ['logs/*/*.csv','logs/*/*.npz','tables/*.csv','figures/*.pdf','figures/*.png',
            'output/pdf/neural-collapse.pdf','data/README.md','data/optdigits.tra',
            'audit/*.txt','audit/*.csv']

def files():
    paths = {ROOT/name for name in PAGES}
    paths.update(ROOT/(name+'.py') for name in SCRIPTS)
    for pattern in PATTERNS:
        paths.update(ROOT.glob(pattern))
    for md in (path for path in paths if path.suffix=='.md'):
        for target in re.findall(r'\]\(([^)]+)\)',md.read_text(encoding='utf8')):
            if target.startswith(('https://','http://','#')):
                continue
            path = (md.parent/target.split('#')[0]).resolve()
            assert path in paths or (path.is_dir() and any(path in p.parents for p in paths)),(md,target)
    return sorted(paths)

def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()

def main():
    paths = files()
    manifest = ROOT/'checksums.sha256'
    hashes = {path.relative_to(ROOT).as_posix():digest(path) for path in paths}
    manifest.write_text(''.join(f'{h}  {path}\n' for path,h in hashes.items()),encoding='utf8',newline='\n')
    hashes[manifest.name] = digest(manifest)
    dest = ROOT/'neural-collapse-reproduction.zip'
    with ZipFile(dest,'w') as z:
        for name in hashes:
            compress = ZIP_STORED if name.endswith(('.npz','.png')) else ZIP_DEFLATED
            z.write(ROOT/name,'neural-collapse/'+name,compress_type=compress)
    with ZipFile(dest) as z:
        assert len(z.namelist())==len(hashes)
        for path,expected in hashes.items():
            with z.open('neural-collapse/'+path) as f:
                if file_digest(f,'sha256').hexdigest()!=expected:
                    raise ValueError(path)
    checksum = digest(dest)
    dest.with_suffix('.zip.sha256').write_text(checksum+'  '+dest.name+'\n',encoding='ascii')
    print(len(hashes),'members verified.',dest.stat().st_size,'bytes.',checksum)
if __name__=='__main__':
    main()
