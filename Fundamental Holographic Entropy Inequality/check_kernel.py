#!/usr/bin/env python3
"""Kernel-check T8 validity (the doubled map) and the facet rank in Lean.

Builds the core modules; for validity lean/TableLogic.lean, the generated data in
lean/Table, every kernel unit, the assembly lean/Table/Top.lean and finally
lean/Validity.lean; for the facet rank lean/FacetLogic.lean, lean/Facet and
lean/T8Facet.lean. Run code/gen_table.py and code/gen_facet.py first.
Every module is compiled from source into a fresh directory. The script
rejects sorry, native code and any axiom beyond propext, Classical.choice and
Quot.sound in the reported theorems.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / 'lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
CORE = ['Interval', 'StarBounds', 'T8', 'Edges', 'Graph', 'TableLogic']


def compile_one(lean: str, out: Path, module: str, log_dir: Path) -> tuple[str, float]:
    src = LEAN_DIR / (module.replace('.', '/') + '.lean')
    target = out / (module.replace('.', '/') + '.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    r = subprocess.run([lean, '-j', '1', '-o', str(target), str(src)], cwd=LEAN_DIR,
                       env=dict(os.environ, LEAN_PATH=str(out)), stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    elapsed = time.monotonic() - start
    (log_dir / (module + '.log')).write_text(r.stdout, encoding='utf-8')
    if r.returncode != 0:
        raise RuntimeError(f'{module} failed:\n{r.stdout[-3000:]}')
    if 'sorry' in r.stdout or 'declaration uses' in r.stdout:
        raise RuntimeError(f'incomplete proof in {module}')
    for report in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', r.stdout):
        extra = {a.strip() for a in report.split(',') if a.strip()} - STANDARD
        if extra:
            raise RuntimeError(f'nonstandard axioms in {module}: {extra}')
    return module, elapsed


def stage(pool: ThreadPoolExecutor, lean: str, out: Path, mods: list[str], log_dir: Path,
          name: str) -> None:
    start = time.monotonic()
    done = 0
    for module, secs in pool.map(lambda m: compile_one(lean, out, m, log_dir), mods):
        done += 1
        if len(mods) <= 12 or secs > 60:
            print(f'  {module} {secs:.1f}s', flush=True)
    print(f'{name}: {done} module(s) in {time.monotonic() - start:.0f}s', flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    local = ROOT / 'tools/lean-4.36.0-windows/bin/lean.exe'
    ap.add_argument('--lean', default=os.environ.get('LEAN_BIN',
                    str(local) if local.is_file() else 'lean'))
    ap.add_argument('--jobs', type=int, default=min(4, max(1, (os.cpu_count() or 2) - 2)))
    ap.add_argument('--keep', type=Path, default=None,
                    help='keep the built oleans and logs in this directory')
    ap.add_argument('--part', choices=['core', 'validity', 'facet', 'all'], default='all')
    a = ap.parse_args()
    if a.jobs < 1:
        ap.error('--jobs must be positive')
    lean = shutil.which(a.lean)
    if not lean:
        ap.error('Lean executable missing. Use --lean /path/to/lean')
    lean = str(Path(lean).absolute())
    subprocess.run([lean, '--version'], check=True)
    meta = json.loads((LEAN_DIR / 'Table/manifest.json').read_text(encoding='utf-8'))
    data = [f'Table.C{i}' for i in range(meta['chunk_files'])] + \
           [f'Table.G{i}' for i in range(meta['group_files'])]
    units = [f'Table.U{i}' for i in range(meta['unit_files'])]
    fmeta = json.loads((LEAN_DIR / 'Facet/manifest.json').read_text(encoding='utf-8'))
    graphs = [f'Facet.G{k}' for k in range(fmeta['graphs'])]
    graphs.sort(key=lambda m: -(LEAN_DIR / (m.replace('.', '/') + '.lean')).stat().st_size)
    cols = [f'Facet.A{i}' for i in range(fmeta['a_files'])]
    rows = [f'Facet.R{i}' for i in range(fmeta['r_files'])]
    reports = [('T8', 'T8.noIntegerContraction'), ('Edges', 'T8.doubled_edges_suffice'),
               ('Graph', 'T8.graph_validity')]
    (ROOT / 'tmp').mkdir(exist_ok=True)
    out = (a.keep or Path(tempfile.mkdtemp(dir=ROOT / "tmp"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        ap.error('--keep must point to a fresh directory')
    log_dir = out / 'logs'
    log_dir.mkdir(exist_ok=True)
    start = time.monotonic()
    try:
        with ThreadPoolExecutor(a.jobs) as pool:
            for m in CORE + ['FacetLogic']:
                stage(pool, lean, out, [m], log_dir, m)
            if a.part in ('facet', 'all'):
                stage(pool, lean, out, graphs + cols, log_dir, 'graph certificates')
                stage(pool, lean, out, ['Facet.Index'], log_dir, 'facet index')
                stage(pool, lean, out, rows, log_dir, 'rank rows')
                stage(pool, lean, out, ['Facet.Top'], log_dir, 'facet assembly')
                stage(pool, lean, out, ['T8Facet'], log_dir, 'facet')
                reports.append(('T8Facet', 'T8.facet'))
            if a.part in ('validity', 'all'):
                stage(pool, lean, out, data, log_dir, 'data')
                stage(pool, lean, out, ['Table.Index'], log_dir, 'index')
                stage(pool, lean, out, units, log_dir, 'kernel units')
                stage(pool, lean, out, ['Table.Top'], log_dir, 'assembly')
                stage(pool, lean, out, ['Validity'], log_dir, 'validity')
                reports.append(('Validity', 'T8.valid'))
        for module, name in reports:
            text = (log_dir / (module + '.log')).read_text(encoding='utf-8')
            print(text, end='')
            if f"'{name}' depends on axioms" not in text:
                raise RuntimeError(f'missing axiom report for {name}')
        print(f'All requested Lean checks passed in {time.monotonic() - start:.0f}s '
              'using only standard axioms.', flush=True)
    finally:
        if a.keep is None:
            shutil.rmtree(out, ignore_errors=True)


if __name__ == '__main__':
    try:
        main()
    except RuntimeError as e:
        sys.exit(str(e))
