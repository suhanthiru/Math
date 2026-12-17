"""Export the stated Lean theorems and recheck them with Nanoda.

Assumes a successful build and lean 4.24.0 on PATH. See formal/README.md
for pinned versions, commands and the optional Mathlib run.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

PUBLIC = """prescribed_packing fixed_edges bridge_packing minimum_packing
root_packing assigned_packing root_with_colors fixed_with_roots
specified_with_colors specified_bridge characterization gastineau_togni""".split()
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


def targets(interop):
    modules = ['Network']
    names = ['Network.Subcubic.' + s for s in PUBLIC]
    if interop:
        modules += ['MathlibPacking', 'Sharpness', 'CycleRank', 'Bridgeless', 'SmallCuts', 'AllCuts']
        names += ['CubicPacking.' + s for s in PUBLIC +
                  ('above_twelve bridge_resistance cycle_rank cubic_resistance bounded_packing '
                   'bridgeless_bound eight_ninths small_cut cut_bound glue_masks resistance_cut').split()]
        names += ['Network.Subcubic.Cut.' + s for s in ('formula','realize','one_blank','glue_any','half_bound')]
        names += ['Network.Net.cycle_bound', 'Network.Subcubic.cycle_rank']
        names += ['Sharpness.Wiring.' + s for s in
                  'question_3_8 exact_counts bridgeless prism_simple'.split()]
    return modules, names


def inspect(path, expected):
    """Check metadata, names and axiom declarations in the 3.1 export."""
    names = {0: ''}
    wanted = set(expected)
    axioms = set()
    h = sha256()
    with path.open('rb') as f:
        header = f.readline()
        h.update(header)
        meta = json.loads(header)['meta']
        print('Metadata', json.dumps(meta, sort_keys=True))
        if meta['format']['version'] != '3.1.0' or meta['lean']['version'] != '4.24.0':
            raise ValueError('Unexpected export format or Lean version')
        for row in f:
            h.update(row)
            if b'"in":' in row:
                obj = json.loads(row)
                if 'in' not in obj:
                    continue
                body = obj.get('str') or obj['num']
                prefix = names[body['pre']]
                suffix = body['str'] if 'str' in body else str(body['i'])
                if obj['in'] in names:
                    raise ValueError('Repeated name index')
                names[obj['in']] = (prefix + '.' if prefix else '') + suffix
            elif row.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(row)['axiom']['name']])
            elif row.startswith(b'{"thm":'):
                wanted.discard(names[json.loads(row)['thm']['name']])
    if wanted or axioms != set(AXIOMS):
        raise ValueError((sorted(wanted), sorted(axioms)))
    print('Export SHA256', h.hexdigest(), 'bytes', path.stat().st_size)
    print('Axioms', sorted(axioms))
    print('Target theorems present', len(expected))
    for target in expected:
        print(' ',target)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--exporter', required=True, type=Path)
    ap.add_argument('--checker', required=True, type=Path)
    ap.add_argument('--library', type=Path, default=Path('formal/.lake/build/lib/lean'))
    ap.add_argument('--mathlib', type=Path, help='include the optional Mathlib modules')
    ap.add_argument('--interface', type=Path, default=Path('.cache/interop'))
    ap.add_argument('--threads', type=int, default=3)
    args = ap.parse_args()
    work = Path('.cache')
    work.mkdir(exist_ok=True)
    stem = 'mathlib' if args.mathlib else 'network'
    data = work / (stem + '.ndjson')
    config = work / (stem + '-nanoda.json')
    libs = [args.library]
    if args.mathlib:
        lib = Path('.lake/build/lib/lean')
        libs += [args.interface, args.mathlib / lib]
        libs += [p / lib for p in sorted((args.mathlib / '.lake/packages').iterdir())
                 if (p / lib).is_dir()]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(str(p.resolve(strict=True)) for p in libs)
    env['LEAN_SYSROOT'] = subprocess.check_output(
        ['lean','--print-prefix'], text=True, encoding='utf-8').strip()
    modules, goals = targets(bool(args.mathlib))
    with data.open('wb') as out:
        subprocess.run([args.exporter.resolve(strict=True), *modules, '--', *goals],
                       env=env, check=True, stdout=out)
    inspect(data, goals)
    types = work / (stem + '-statements.txt')
    # Nanoda opens its pretty printer destination without truncation.
    types.write_bytes(b'')
    settings = {
        'export_file_path': data.as_posix(), 'use_stdin': False,
        'num_threads': args.threads, 'stack_size_bytes': 268435456,
        'permitted_axioms': AXIOMS, 'unpermitted_axiom_hard_error': True,
        'unsafe_permit_all_axioms': False,
        'nat_extension': True, 'string_extension': True,
        'pp_declars': goals, 'pp_output_path': types.as_posix(),
        'pp_options': {'proofs': False, 'width': 100},
        'print_success_message': True,
    }
    config.write_text(json.dumps(settings,indent=2) + '\n', encoding='utf-8')
    print('Nanoda options',json.dumps({k:v for k,v in settings.items() if k != 'pp_declars'}),flush=True)
    answer = subprocess.check_output([args.checker.resolve(strict=True),config],
                                     text=True,encoding='utf-8')
    print(answer.strip())
    if not re.fullmatch(r'Checked [1-9]\d* declarations with no errors', answer.strip()):
        raise ValueError('Unexpected checker response')
    printed = types.read_text(encoding='utf-8')
    absent = [g for g in goals if g not in printed]
    if absent:
        raise ValueError(('Missing pretty-printed target',absent))
    print('Checked statements saved to', types.as_posix())


if __name__ == '__main__':
    main()
