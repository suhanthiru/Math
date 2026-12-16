"""Known point quotients in trace notation to test the 256-slice solver."""
from upper import *
from collections import Counter
def find_points(n=3):
    todo={1:1,2:17,3:273}
    seen={k:set()for k in todo}
    for i,s in enumerate(reps()):
        for h,v in enumerate(zip(*s)):
            for p,m in Counter(v).items():
                r=rank(p)
                if m!=2 or r not in todo:continue
                a=todo[r]
                g,j=transporter(p,p,[a])
                orig=[action(g,j,I,t)for t in rotate(s,h)]
                assert len(verify(orig,[]))==23
                sol=verify(orig,[a])
                assert len(sol)==21
                key=tuple(sorted(min(u,u^a)for u,b,c in sol))
                if key in seen[r]:continue
                seen[r].add(key)
                print('a',a,'record',i,'rotation',h,'transport',g,j,'distinct',len(set(key)),flush=True)
                if len(seen[r])>=n:del todo[r]
            if not todo:break
        if not todo:break
    for k,a in enumerate((1,17,273),1):
        assert seen[k]
        Path(f'positive{a}.txt').write_text(''.join(' '.join(map(str,y))+'\n' for y in sorted(seen[k])),encoding='ascii')
if __name__=='__main__':find_points()

