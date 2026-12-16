"""Build the standalone certificate readers or the discovery programs.

Run from the supplement root. Uses cc (GCC/Clang) or python -m ziglang cc
on 64-bit Windows. --out is useful for testing while binaries are in use.
The external nauty generators are optional and built separately.
"""
from pathlib import Path
import argparse,os,sys,subprocess,shlex

CHECKS={
    'check_four':('check_four',),
    'cover':('cover',),
    'compare':('compare',),
    'circuits':('circuits',),
    'check_pack':('check_pack',),
    'check_marked':('check_marked',),
    'check_balanced':('check_marked','BALANCE_ALL'),
    'check_three':('check_marked','BALANCE_ALL','TRIPOD'),
    'check_center':('check_center',),
    'check_color':('check_color',),
    'fastcanon':('fastcanon',)
}
DISCOVERY={
    'game3':('color_game','Q=3'),
    'game4':('color_game','Q=4'),
    'game_marks':('game_marks',),
    'dd':('dd',),
    'augment':('augment',),
    'pack':('pack',),
    'marked':('marked',),
    'balanced':('marked','BALANCE_ALL'),
    'fastbal':('marked','BALANCE_ALL','FAST_BALANCE'),
    'three':('marked','BALANCE_ALL','TRIPOD'),
    'center':('center',),
    'root_fast':('root_fast',),
    'colorbase':('colorbase',),
    'kernels':('kernels',)
}

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--checkers',action='store_true',help='only stand-alone verification')
    arg.add_argument('--out',type=Path,default=Path('.work'))
    arg.add_argument('--generic',action='store_true',help='omit -march=native')
    arg.add_argument('programs',nargs='*',help='build named targets only')
    a=arg.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    targets=CHECKS if a.checkers else {**CHECKS,**DISCOVERY}
    if os.name=='nt':
        for v,t in [('ZIG_GLOBAL_CACHE_DIR','zigcache'),('ZIG_LOCAL_CACHE_DIR','ziglocal')]:
            os.environ.setdefault(v,str((Path('.work')/t).absolute()))
        default=[sys.executable,'-m','ziglang','cc']
    else:default=['cc']
    cmd=shlex.split(os.environ['CC']) if 'CC' in os.environ else default
    for name in a.programs or targets:
        source,*defines=targets[name]
        flags=['-O3','-std=c11','-Wall','-Wextra']
        if not a.generic:flags+=['-march=native']
        if name=='kernels':
            flags+=['-shared']
            if os.name!='nt':flags+=['-fPIC']
            ext='.dll' if os.name=='nt' else '.so'
        else:ext='.exe' if os.name=='nt' else ''
        args=[*cmd,*flags,*['-D'+x for x in defines],'src/'+source+'.c',
              '-o',str(a.out/(name+ext))]
        if os.name!='nt':args+=['-lm']
        print(' '.join(args),flush=True)
        subprocess.run(args,check=True)
    print('BUILD_OK',flush=True)

if __name__=='__main__':main()
