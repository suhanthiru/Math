"""Two adjacent black partners of a black edge, certified by three methods."""
from flows import graph6,flow,valid,direct,smooth
from factors import factors
from reconnect import need,inspect
from pathlib import Path
from itertools import combinations
import json

INPUT='[?HI?eO???C?_?OCa_?CP_???CG??O?g??GC???w@_??@O@?O?????_c???OO??B'

SECOND=']??Y?EG??C?AP??Bo@A?`C????K_??Q?C_???C?H?G????a?O?G???Bc????@??@??A?G??C?W'

def graph(source,i1,i2):
    n,H=graph6(source)
    need(n in [28,30] and len(H)*2==3*n)
    need(flow(n,H) is None and direct(n,H) is None)
    E=H.copy()
    for i,z in [(i1,n),(i2,n+1)]:
        a,b=E[i];E[i]=(a,z);E.append((b,z))
    E.append((n,n+1))
    E.sort(key=lambda e:e[::-1])
    n+=2
    s=''.join('1' if (i,j) in E else '0' for j in range(n) for i in range(j))
    s+='0'*(-len(s)%6)
    g=chr(n+63)+''.join(chr(int(s[k:k+6],2)+63)for k in range(0,len(s),6))
    need(graph6(g)==(n,E))
    return g,n,E

def example(source,i1,i2,flanks,name):
    g,n,E=graph(source,i1,i2)
    ct,W,C,P,L=inspect(n,E)
    need(ct>0 and ct%2==0)
    B=sorted(set(range(len(E)))-W)
    e=E.index((n-2,n-1));f,h=(E.index(t) for t in flanks)
    need(all(t in B for t in (e,f,h)) and (f,e) in P and (h,e) in P)
    cert={'input':source,'graph6':g,'edges':E,'black':B,'test':[e,f,h],'base':flow(n,E),
          'white':{},'all_matchings':[]}
    need(valid(n,E,cert['base']) and direct(n,E) is not None)
    for j in range(len(E)):
        y=flow(n,E,j)
        need((y is not None)==(j in W)==(direct(n,smooth(n,E,j)) is not None),'status',j)
        if y is not None:
            need(valid(n,E,y,j))
            cert['white'][j]=y
    for M,D,I in factors(n,E):cert['all_matchings'].append([M,D,I])
    pairs=[list(p) for p in combinations(B,2) if p in P]
    cert['black_partners']=pairs
    cert['two_matching_witnesses']=[P[f,e],P[h,e]]
    print(g)
    print('black',B,[E[k]for k in B],'white',len(W),'partners',pairs)
    print('focus',e,f,h,'perfect matchings',len(cert['all_matchings']),'even factors',len(L),'colorings up to names',ct//2)
    print('witnesses',cert['two_matching_witnesses'])
    Path('certificates/'+name+'.json').write_bytes((json.dumps(cert,separators=(',',':'))+'\n').encode('ascii'))
def main():
    example(INPUT,31,41,[(10,15),(10,20)],'partner')
    example(SECOND,3,44,[(7,19),(7,24)],'partner32')
if __name__=='__main__':main()
