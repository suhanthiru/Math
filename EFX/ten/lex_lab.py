"""Isolated search for profiles with incomplete lexicographic maxima.
Generates discovery code only. Verify any survivor by direct enumeration.
"""
from pathlib import Path
import subprocess
import sys
import os

work=Path('local')
work.mkdir(exist_ok=True)
for k in ('TMP','TMPDIR','TEMP'):os.environ[k]=str(work.resolve())

def sub(s,old,new,n=1):
    if s.count(old)!=n:raise ValueError((old,s.count(old)))
    return s.replace(old,new)

core=Path("terminal.rs").read_text()
core=sub(core,'        if a.iter().sum::<usize>() == 1023 {\n            return None;\n        }\n','')
core=sub(core,'if !self.full\n                && (match self.c.rule {','if (match self.c.rule {')
src=Path("engine.rs").read_text()
src=sub(src,'mod exact;', '#[path="../exact.rs"] mod exact;')
src=sub(src,'include!("oracle.rs");', 'include!("../oracle.rs");')
src=sub(src,'include!("terminal.rs");',core)
src=sub(src,'self.model[i][g]','(1024*self.model[i][g]+(1i64<<g))',2)
src=sub(src,'    fn save(&self, path: &str) {',r'''    fn save(&self, path: &str) {
        let mut g = std::fs::File::create(format!("{path}.profile")).unwrap();
        writeln!(g, "[{:?},{:?}]", self.model, self.urgency).unwrap();''')
(work/'lexonly.rs').write_text(src,encoding='utf-8')
target=work/('lexonly.dll' if os.name=='nt' else 'lexonly.so')
subprocess.run(['rustc','--edition=2021','--cfg','engine','--crate-type','cdylib','-C','overflow-checks=yes','-O',str(work/'lexonly.rs'),'-o',str(target)],check=True)
