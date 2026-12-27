"""Run all primary checks, verifying distributed JSON summaries byte for byte."""
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
STEPS=[('test_witness',None),('singleton',None),('pair_product','pair_product.json'),
       ('check_three',None),('check_four','four.json'),('check_neighbor','neighbor.json'),
       ('extend','extension.json'),('combine','combined.json')]


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    env=dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
             MKL_NUM_THREADS='1', PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1',
             TMP=str(ROOT),TEMP=str(ROOT),TMPDIR=str(ROOT))
    start=time.monotonic()
    for step,output in STEPS:
        print('Running',step,flush=True)
        target=ROOT/output if output else None
        expected=target.read_text(encoding='utf8') if target and target.exists() else None
        subprocess.run([sys.executable,'-B','-u',step+'.py'],env=env,cwd=ROOT,check=True)
        if expected is not None and target.read_text(encoding='utf8')!=expected:
            raise ValueError('Unexpected certificate output for '+step)
    print('ALL PRIMARY CHECKS PASS in %.1f seconds'%(time.monotonic()-start))


if __name__=='__main__':
    main()
