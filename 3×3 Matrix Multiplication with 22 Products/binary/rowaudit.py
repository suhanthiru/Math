"""Independent fiber checks using the projection onto the exterior B-space."""
from rowspace import *
from collections import Counter

def verify18(path):
    counts=Counter()
    for line in Path(path).read_text().splitlines():
        who,n,h,*v=map(int,line.split())
        if n!=18:continue
        counts['sets']+=1
        d0,d1=v[:2]
        s=list(zip(*[iter(v[2:])]*3))
        h=basis(b for i,(_,b,_) in enumerate(s)if(d0|d1)>>i&1)
        assert len(h)==4
        for d,e in permutations(range(1,8),2):
            def block(b):return bd(b,d)|(bd(b,e)<<3)
            # Choose any complement of the image of H in F_2^6.
            pack=list(map(block,h))
            if len(basis(pack))!=4:continue
            counts['dirs']+=1
            for i in range(6):
                if len(basis(pack+[1<<i]))>len(pack):pack.append(1<<i)
            assert len(pack)==6
            p,k=eliminator(pack)
            args=[solve(p,1<<j)for j in range(6)]
            images=[solve(p,block(b))for _,b,_ in s]
            col=[(b if d0>>i&1 else 0)|((b if d1>>i&1 else 0)<<9)
                 for i,(_,b,c)in enumerate(s)]
            hs=span(h)
            for x in range(256):
                counts['projs']+=1
                # Send the last two basis directions anywhere in H.
                tab=[0,x&15,x>>4,(x&15)^(x>>4)]
                def proj(z):return (z&15)^tab[z>>4]
                vec=[proj(r)for r in images]
                cols=[a|((sum(vec[i]<<(4*t)for t in bits(c)))<<18)
                     for i,(a,(_,b,c))in enumerate(zip(col,s))]
                # On each top coordinate the other-column error must be
                # in span{P_j, Q_j} tensor C'. Relax the common unknowns.
                for j in range(3):
                    u,w=proj(args[j]),proj(args[j+3])
                    extra=[r<<(18+4*t)for r in (u,w) for t in (1,2,4,5,7,8)]
                    piv,k=eliminator(cols+extra)
                    if solve(piv,hs[u]|(hs[w]<<9)) is None:
                        counts['first obstruction at '+str(j)]+=1
                        break
                else:counts['unchecked']+=1
    print(dict(counts),flush=True)
    return counts

def verify17():
    for who,s in enumerate(references()):
        cnt=Counter()
        digest=sha256()
        for w,d in restore(s):
            for w,y,k in possible(w,d,cnt):
                for t in bases(w,d,y,k,cnt):
                    assert all(a<8 for a,_,_ in t[:6])
                    moves=[(i,j)for i in range(6)for j in range(6,23)if t[i][1]==t[j][1]]
                    assert len(set(sum(([i,j]for i,j in moves),[])))==2*len(moves)
                    for mask in range(1<<len(moves)):
                        v=t.copy()
                        for h in bits(mask):
                            i,j=moves[h];u,b,c=v[i];a,_,z=v[j]
                            v[i]=(u^a,b,c);v[j]=(a,b,c^z)
                        assert sum(a<8 for a,_,_ in v)==6-mask.bit_count()
                        out=[(a,b,tr(c))for a,b,c in v]
                        assert not residual(out) and not list(collisions(out))
                        cnt['lifts']+=1
                        digest.update(struct.pack('<69H',*(x for term in sorted(v)for x in term)))
        print(who,cnt['cert'],cnt['lifts'],digest.hexdigest(),flush=True)
        assert (cnt['cert'],cnt['lifts'])==[(63372,146868),(22554,48898)][who]
if __name__=='__main__':
    assert __debug__
    which=sys.argv[1]if len(sys.argv)>1 else 'both'
    if which!='17':
        r=verify18(sys.argv[2]if len(sys.argv)>2 else Path(__file__).with_name('rowsets.txt'))
        assert (r['sets'],r['dirs'],r['projs'])==(92,2208,565248)
        assert not r['unchecked']
    if which!='18':verify17()

