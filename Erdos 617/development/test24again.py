"""Record cumulative counters per completed parameter and control cache use."""
import sys
from measure2 import use,time
sys.stdout=open('development/test24again.txt','w',buffering=1)
def tidy():
    if use()[3]>230:
        for key in tuple(globals().values()):
            if hasattr(key,'cache_clear'):key.cache_clear()
    return True
src=open('verify24.py',encoding='utf-8').read()
src=src.replace('    for lam in range(E//q+1):','    for lam in range(E//q+1):\n        tidy()').replace('            if result is not None:',"            print('Complete', r, *tests[-1], rounds,selected,use())\n            if result is not None:")
sys.argv.append('24')
exec(src)
