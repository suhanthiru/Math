"""Instrument the pinned October verifier to score one graph per isomorphism class."""
from pathlib import Path
from math import comb
from itertools import combinations
import subprocess,os,shutil
root=Path('october/cache')
src=(root/'independent_exact_oracle.cpp').read_text()
# Use the same exact Gram tables; replace raw-extension iteration only.
start=src.index(' vector<ThreadBest> best(nth);')
terms=src[src.index('   array<uint16_t,28>feat{};'):src.index('   best[tid].count++;')]
edge=[]
for i,j,k in combinations(range(7),3):
    edge.append(i+comb(j,2)+comb(k,3))
src=src[:start]+r'''
 ifstream rows("correia/hosts.txt");
 ofstream scores("october/scores.txt");
 vector<vector<int>> idx;
 for(int v=0;v<7;v++){
    vector<int> a;
    for(int i=0;i<35;i++)
        if(find(t7[i].begin(),t7[i].end(),v)==t7[i].end())a.push_back(i);
    idx.push_back(a);
 }
 int colex[]={'''+','.join(map(str,edge))+r'''};
 uint64_t h;
 while(rows>>h) {
    string rest; getline(rows,rest);
    uint64_t m7=0;
    for(int i=0;i<35;i++) m7|=((h>>colex[i])&1)<<i;
    __int128 num=0;
    for(auto &a:idx) {
        unsigned sub=0;
        for(int i=0;i<20;i++) sub|=((m7>>a[i])&1)<<i;
        int sid=supportIndex.at(canon.at(sub));
        num+=classnum.at(sid);
    }
'''+terms+r'''
    scores<<h<<" "<<m7<<" "<<i128str(num)<<"\n";
 }
}
'''
cpp=root/'classes.cpp'
cpp.write_text(src)
compiler=next(Path('.deps').glob('llvm-mingw-*/bin/clang++.exe'),None) or 'c++'
exe=root/('classes.exe' if os.name=='nt' else 'classes')
subprocess.run([compiler,'-static','-std=c++17','-O3',str(cpp),'-o',str(exe)],check=True)
subprocess.run([str(exe),'jeong/certificate/h6_all_reps.txt',str(root/'support.txt'),
                str(root/'candidate.bin'),'unused','1'],check=True)
den=322560000000000000
peak=179920412317534044
counts=[0]*8
best=[]
for j,line in enumerate(open('october/scores.txt')):
    h,m,n=map(int,line.split())
    assert n<=peak
    gap=peak-n
    for i in range(8):
        counts[i]+=gap*10**(i+1)<=den
    if gap*10**6<=den:best.append((gap,h,m))
assert j+1==1295600 and min(best)[0]==0
print("Counts for slack <= 10^(-k), k=1..8",counts)
best.sort()
with open('october/near.tsv','w') as out:
    print('gap_numerator','colex','lex','edges','degrees',sep='\t',file=out)
    for gap,h,m in best:
        d=[0]*7
        for t,e in enumerate(combinations(range(7),3)):
            for v in e:d[v]+=(m>>t)&1
        print(gap,h,m,m.bit_count(),','.join(map(str,d)),sep='\t',file=out)
print('Largest five',best[:5])
