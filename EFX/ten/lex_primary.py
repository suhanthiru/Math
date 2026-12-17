"""Isolated search for profiles with a strictly higher first utility at a partial maximum.
The --policy argument for hybrid.py is 60 + 256 * primary_role.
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
core=sub(core,'    rule: usize,','    rule: usize,\n    primary: usize,')
core=sub(core,'rule: policy >> 3,','rule: (policy >> 3) & 7,\n            primary: policy >> 8,')
core=sub(core,'a.iter().sum::<usize>() == 1023 {','a.iter().sum::<usize>() == 1023 && a[self.primary] == self.base[self.primary] {')
core=sub(core,'if !self.full\n                && (match self.c.rule {','if (!self.full || i == self.c.primary)\n                && (match self.c.rule {')
core=sub(core,'        self.processed = self.cols.len();','''        for j in 0..4 {
            if j != c.primary {
                self.add(&[self.precedes[c.primary][j]]);
            }
        }
        self.processed = self.cols.len();''')
src=Path("engine.rs").read_text()
src=sub(src,'mod exact;', '#[path="../exact.rs"] mod exact;')
src=sub(src,'include!("oracle.rs");', 'include!("../oracle.rs");')
src=sub(src,'include!("terminal.rs");',core)
src=sub(src,'self.model[i][g]','(1024*self.model[i][g]+(1i64<<g))',2)
src=sub(src,'    fn save(&self, path: &str) {',r'''    fn save(&self, path: &str) {
        let mut g = std::fs::File::create(format!("{path}.profile")).unwrap();
        writeln!(g, "[{:?},{:?}]", self.model, self.urgency).unwrap();''')
(work/'lexmax.rs').write_text(src,encoding='utf-8')
target=work/('lexmax.dll' if os.name=='nt' else 'lexmax.so')
subprocess.run(['rustc','--edition=2021','--cfg','engine','--crate-type','cdylib','-C','overflow-checks=yes','-O',str(work/'lexmax.rs'),'-o',str(target)],check=True)
