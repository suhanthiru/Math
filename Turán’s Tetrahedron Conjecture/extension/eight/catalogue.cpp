// Make orbit representatives of partially oriented K8 with at most k holes.
// Orbit coverage is checked by a separate program, auditcat.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=array<int,8>;
using word=uint32_t;
using mask=uint64_t;
int ix[8][8],u[28],v[28];
vector<P> group;
struct Act {
    word signs=0, image[28]={};
};
word permute(word g, const P&p) {
    word s=0;
    for(;g;g&=g-1) {
        int i=countr_zero(g);
        s|=1U<<ix[p[u[i]]][p[v[i]]];
    }
    return s;
}
uint64_t complete(int d) {
    uint64_t n=1;
    for(int i=1;i<=d;i++)n=n*(29-i)/i;
    return n;
}
mask total=0, mass=0;
void make(word holes, int orbit, const vector<P>&stab, ofstream&out){
    int pos[28],n=0;
    for(int i=0;i<28;i++)if(!(holes>>i&1))pos[i]=n++;
    vector<Act> actions;
    for(auto&p:stab) {
        Act a;
        for(int i=0;i<28;i++)if(!(holes>>i&1)) {
            int x=p[u[i]], y=p[v[i]], j=ix[x][y];
            assert(!(holes>>j&1));
            a.image[pos[i]]=1U<<pos[j];
            if(x>y)a.signs|=1U<<pos[j];
        }
        actions.push_back(a);
    }
    vector<mask> seen((1U<<n)/64,0);
    mask here=0,labelled=0;
    for(word w=0;w<1U<<n;w++)if(!(seen[w/64]>>(w%64)&1)) {
        mask r=0;
        for(int i=0;i<28;i++)if(!(holes>>i&1)){
            int a=u[i], b=v[i];
            if((w>>pos[i])&1)swap(a,b);
            r|=mask(1)<<(8*a+b);
        }
        int count=0,fixes=0;
        for(auto&a:actions) {
            word z=a.signs;
            for(word m=w;m;m&=m-1)z^=a.image[countr_zero(m)];
            assert(z>=w);
            fixes+=z==w;
            mask t=mask(1)<<(z%64);
            if(!(seen[z/64]&t))++count;
            seen[z/64]|=t;
        }
        assert(count*fixes==int(stab.size()));
        word size=orbit*count;
        out.write(reinterpret_cast<const char*>(&r),8);
        out.write(reinterpret_cast<const char*>(&size),4);
        here++;labelled+=size;
    }
    assert(labelled==(mask(orbit)<<n));
    total+=here;mass+=labelled;
    cout<<"graph "<<holes<<" size "<<orbit<<" stabilizer "<<stab.size()
        <<" count "<<here<<" mass "<<labelled<<" cumulative "<<total<<endl;
}
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    static_assert(endian::native==endian::little);
    int low=stoi(argv[1]),high=stoi(argv[2]);
    if(low<0||high>7||low>high)return 2;
    ofstream out(argv[3],ios::binary);
    assert(out);
    for(int j=1,k=0;j<8;j++)for(int i=0;i<j;i++,k++){
        ix[i][j]=ix[j][i]=k;u[k]=i;v[k]=j;
    }
    P p{0,1,2,3,4,5,6,7};
    do{group.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int k=low;k<=high;k++) {
        mask start=mass;
        set<word> seen;
        // Increasing k-subsets in bit order.
        for(word t=(1U<<k)-1;t<(1U<<28);) {
            if(!seen.count(t)) {
                vector<P> stab;
                size_t first=seen.size();
                for(auto&a:group){
                    word q=permute(t,a);assert(q>=t);seen.insert(q);
                    if(q==t)stab.push_back(a);
                }
                int orbit=int(seen.size()-first);
                assert(orbit*stab.size()==40320);
                make(t,orbit,stab,out);
            }
            if(!t)break;
            word b=t&-t,f=t+b;
            t=f|(((f^t)>>2)/b);
        }
        assert(seen.size()==complete(k));
        assert(mass-start==(complete(k)<<(28-k)));
    }
    out.close();assert(out);
    cout<<"TOTAL "<<total<<" MASS "<<mass<<endl;
}
