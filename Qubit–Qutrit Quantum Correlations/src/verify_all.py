"""Run independent verifiers in a fixed order from the distribution root.

Only the 'replay' group uses optimizer outputs. Theorems use the 'proof'
and 'rust' groups. Reproduction does not run pip, Lake, or a solver.
See README for Lean and certificate discovery.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import os
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[1]

# Arguments are split at spaces only in this fixed internal list.
PROOFS="""check_qubit_lift
check_qubit_lift_poly
check_qubit_optimum
check_qubit_optimum_int
check_weighted
check_weighted_poly
check_variance
check_tri --table
check_covariance
check_grid
check_wy
check_wy_grid
check_shape
check_shape_grid
check_uniform_q
check_uniform_q_poly
check_uniform_reverse
check_uniform_reverse_poly
check_fairbob
check_peak
check_peak_poly
check_peak inputs/peak68.json
check_peak_poly inputs/peak68.json
check_cone inputs/cone.json
check_cone_poly inputs/cone.json
check_cone inputs/cone2.json
check_cone_poly inputs/cone2.json
check_cone inputs/cone3.json
check_cone_poly inputs/cone3.json
check_triangle
check_front
check_front_grid
check_front_scalar
check_purity
check_uniform --independent --table
check_threshold --arb --table
check_field
check_field_independent
check_tracial
check_tracial_arb
check_oblique_bob
check_planes
check_rare_curve
check_binary
check_plane
check_plane_arb
check_rare_bob"""
EXAMPLES="""controls
checks
check_plane_examples
check_marginal_example
check_shape_example
check_uniform_example
check_peak_example
check_conjugation
check_score_example
check_variance_example
check_skew_curve
check_triangle_examples
check_transfer
check_attenuation
check_attenuation_charts
normalized --control
check_purity_example
purity_stress
check_region
flat_fisher
check_reflections
check_markov
check_trace_obstruction
check_spin
check_spin_int
check_hellinger
check_radial
check_high_peak
quartic
endpoint
four_tables"""
REPLAY="""interval_gram --also-reconstructed
independent
replay --verify
separable --verify
audit_results
check_single
check_channel
check_normalized --total 216 --all-mp"""
RUST=['check_planes','binary','rare_verify','check_oblique','oblique_integer',
      'commuting_score','check_score']
def tasks(g):
    for block,group in [(PROOFS,'proof'),(EXAMPLES,'examples'),(REPLAY,'replay')]:
        if group not in g:continue
        for row in block.splitlines():
            fn,*args=row.split()
            yield [sys.executable,'src/'+fn+'.py',*args]
    if 'tests' in g:
        yield [sys.executable,'-m','pytest','-q']
    if 'rust' in g:
        for name in RUST:
            exe='tmp/validate-'+name+('.exe' if os.name=='nt' else '')
            yield ['rustc','--edition=2021','-O','-C','overflow-checks=yes','src/'+name+'.rs','-o',exe]
            yield [exe]
            if name=='oblique_integer':
                yield [exe,'--equal']

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    groups=['proof','rust','examples','replay','tests']
    ap.add_argument('--groups',choices=groups,nargs='+',default=groups)
    ap.add_argument('--log',type=Path,default=Path('tmp/validation.txt'))
    args=ap.parse_args()
    os.chdir(ROOT)
    Path('tmp').mkdir(exist_ok=True)
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',
             PYTHONUTF8='1',PYTHONPATH='src',PYTHONUNBUFFERED='1')
    nfail=0
    jobs=list(tasks(set(args.groups)))
    with args.log.open('w',encoding='utf-8') as f:
        print(datetime.now(timezone.utc).isoformat(),sys.version,file=f,flush=True)
        for n,cmd in enumerate(jobs,1):
            name=' '.join((['python']+cmd[1:]) if cmd[0]==sys.executable else cmd)
            print(f'[{n}/{len(jobs)}]',name,flush=True)
            print('\n$ '+name,file=f,flush=True)
            start=time.monotonic()
            done=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT)
            elapsed=time.monotonic()-start
            code=done.returncode
            msg=f'Exit {code} after {elapsed:.2f}s'
            print(msg,file=f,flush=True)
            if code:
                print('Failed',name,msg,flush=True)
                nfail+=1
        msg=f'{len(jobs)-nfail}/{len(jobs)} commands passed'
        print(msg,file=f)
        print(msg,flush=True)
    if nfail: raise SystemExit(1)
if __name__=='__main__': main()
