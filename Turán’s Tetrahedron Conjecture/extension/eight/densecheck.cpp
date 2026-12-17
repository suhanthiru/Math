// Standalone proof verifier. Does not use the search code or choose splits.
// Rebuilds an independent matrix for each ray, multiplies explicitly at leaves.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <string>
#include <cstring>
using namespace std;
using U=uint64_t;
using I=int64_t;
struct Ray{ int x[8], M[8][8]; };
static int X[56],Y[56],Z[56],a[28],b[28];
static U triple(int i,int j,int k) {
    assert(i!=j&&j!=k&&k!=i);
    int l=min({i,j,k}),h=max({i,j,k}),m=i+j+k-l-h;
    return U(1)<<(l+m*(m-1)/2+h*(h-1)*(h-2)/6);
}
struct Checker {
    Ray E[8];
    U r,h,cap,isolated;
    uint64_t records=0,checks=0,nodes=0,exceptions=0,expanded=0,group=0;
    uint64_t index=0;
    vector<unsigned char> code;
    size_t cursor;
    ofstream pending;
    bool edge(int i,int j)const{return (r>>(i*8+j))&1;}
    bool adj(int i,int j)const{return edge(i,j)||edge(j,i);}
    int A(int i,int j,int k)const{
        if(i==j)return edge(i,k);
        if(j==k)return edge(j,i);
        if(k==i)return edge(k,j);
        return !!(h&triple(i,j,k));
    }
    void bounds(){
        cap=0;isolated=0;int n=0;
        for(int i=0;i<8;i++){
            assert(!edge(i,i));
            for(int j=i+1;j<8;j++){
                assert(!edge(i,j)||!edge(j,i));
                n+=adj(i,j);
                for(int k=j+1;k<8;k++){
                    int d[8]={};
                    for(int x:{i,j,k})for(int y:{i,j,k})d[x]+=edge(x,y);
                    if(max({d[i],d[j],d[k]})<2)cap|=triple(i,j,k);
                    if(adj(i,j)+adj(j,k)+adj(i,k)<2)isolated|=triple(i,j,k);
                }
            }
        }
        assert(n>=21);
    }
    // Independent maximal extension check by minimal hitting sets. Introduce
    // the tetrahedra one at a time and remove dominated candidate deletions.
    set<U> maximal() const{
        vector<U> del{0};
        for(int i=3;i<8;i++)for(int j=2;j<i;j++)for(int k=1;k<j;k++)for(int l=0;l<k;l++){
            U q=triple(i,j,k)|triple(i,j,l)|triple(i,k,l)|triple(j,k,l);
            if(q&~cap)continue;
            set<U> add;
            for(U v:del){
                if(q&v)add.insert(v);
                else for(U t=q;t;t&=t-1)add.insert(v|(t&-t));
            }
            del.clear();
            for(U v:add){
                bool redundant=false;
                for(U old:del)if(!(old&~v)){redundant=true;break;}
                if(!redundant)del.push_back(v);
            }
        }
        set<U> required;
        for(U v:del) {
            U f=cap^v;bool ok=true;
            for(int i=0;i<8&&ok;i++)for(int j=0;j<8;j++)if(i!=j&&!adj(i,j)){
                bool blocked=false;
                for(int k=0;k<8;k++)if(edge(i,k)&&(triple(i,j,k)&f))blocked=true;
                if(!blocked){ok=false;break;}
            }
            if(ok)required.insert(f);
        }
        return required;
    }
    unsigned symbol(){
        assert(cursor<code.size());return code[cursor++];
    }
    void branch(int depth){
        assert(depth<=80);
        unsigned c=symbol();nodes++;
        if(c<28){
            int i=a[c],j=b[c];
            Ray sum;
            int norm=0;
            for(int l=0;l<8;l++){
                sum.x[l]=E[i].x[l]+E[j].x[l];norm+=sum.x[l];
                for(int t=0;t<8;t++)sum.M[l][t]=E[i].M[l][t]+E[j].M[l][t];
            }
            assert(norm<=10000);
            for(int v:{i,j}){
                Ray saved=E[v];E[v]=sum;branch(depth+1);E[v]=saved;
            }
        }else if(c>=32&&c<60){
            int i=a[c-32],j=b[c-32];
            for(auto&u:E)assert(u.M[i][i]+u.M[j][j]<=2*u.M[i][j]);
        }else{
            assert(c>=96&&c<112);
            for(int i=0;i<8;i++){
                I coeff[8]={};
                if(c<104){
                    for(int u=0;u<8;u++)coeff[u]=E[i].M[c-96][u];
                }else{
                    for(int t=0;t<8;t++)if(E[i].x[t])
                        for(int u=0;u<8;u++)coeff[u]+=I(E[i].x[t])*E[c-104].M[t][u];
                }
                for(int j=i;j<8;j++){
                    I lhs=0;
                    for(int u=0;u<8;u++)lhs+=I(E[j].x[u])*coeff[u];
                    assert(lhs>=(i==j));
                }
            }
        }
    }
    void verify(){
        checks++;
        assert(!(h&~cap));
        if(!code.size()){
            ++exceptions;pending<<index<<' '<<r<<' '<<h<<'\n';return;
        }
        if(code.front()==64){
            assert(code.size()==1&&!(isolated&h));
        }else if(code.front()==65){
            assert(code.size()==10&&code[1]<56);
            int u=X[code[1]],v=Y[code[1]],w=Z[code[1]];
            assert(code[2+u]==0&&code[2+v]==1&&code[2+w]==2);
            for(int i=0;i<8;i++){
                assert(code[2+i]<3);
                for(int j=0;j<8;j++)assert(A(i,j,u)+A(i,j,v)+A(i,j,w)<=2-int(code[2+i]==code[2+j]));
            }
        }else{
            for(int i=0;i<8;i++)for(int j=0;j<8;j++){
                E[i].x[j]=i==j;
                for(int k=0;k<8;k++)E[i].M[j][k]=5-9*A(i,j,k);
            }
            cursor=0;branch(0);assert(cursor==code.size());
        }
    }
    void one(istream&stream,U graph,U id){
        index=id;records++;
        stream.read(reinterpret_cast<char*>(&r),8);assert(stream&&r==graph);
        bounds();set<U> got;
        while(true){
            stream.read(reinterpret_cast<char*>(&h),8);assert(stream);
            if(h==~U(0))break;
            assert(got.insert(h).second);
            uint32_t n;
            stream.read(reinterpret_cast<char*>(&n),4);assert(stream&&n<=50000);
            code.resize(n);
            if(n)stream.read(reinterpret_cast<char*>(code.data()),n);
            assert(stream);verify();
        }
        if(got.size()==1&&*got.begin()==cap)group++;
        else{
            assert(got==maximal());expanded++;
        }
    }
};
int main(int argc,char**argv){
    // catalogue, shard, modulus, max cases, trace (or - for stdin), output prefix
    if(argc!=7)return 2;
    static_assert(endian::native==endian::little);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n=0;
    for(int j=1;j<8;j++)for(int i=0;i<j;i++){
        a[n]=i;b[n++]=j;
        for(int k=0;k<i;k++){
            int idx=countr_zero(triple(i,j,k));
            X[idx]=k;Y[idx]=i;Z[idx]=j;
        }
    }
    ifstream cat(argv[1],ios::binary);assert(cat);
    U slot=stoull(argv[2]),mod=stoull(argv[3]),stop=stoull(argv[4]);
    assert(slot<mod);
    string base=argv[6];
    ifstream trace;istream*src=&cin;
    if(string(argv[5])!="-"){trace.open(argv[5],ios::binary);assert(trace);src=&trace;}
    Checker C;C.pending.open(base+".pending");assert(C.pending);
    U id=0,mass=0;
    while(true){
        U r;uint32_t count;
        cat.read(reinterpret_cast<char*>(&r),8);
        if(!cat){assert(cat.eof()&&cat.gcount()==0);break;}
        cat.read(reinterpret_cast<char*>(&count),4);assert(cat);
        if(id%mod==slot&&(!stop||C.records<stop)){
            C.one(*src,r,id);mass+=count;
        }
        id++;
    }
    assert(src->peek()==EOF&&src->eof());
    assert(id>=mod&&C.records==min((id-1-slot)/mod+1,stop?stop:id));
    C.pending.close();assert(C.pending);
    ofstream out(base+".checked");assert(out);
    out<<"shard "<<slot<<" modulus "<<mod<<" limit "<<stop<<" total "<<id
       <<" records "<<C.records<<" mass "<<mass<<" grouped "<<C.group
       <<" expanded "<<C.expanded<<" checks "<<C.checks<<" deferred "<<C.exceptions<<" nodes "<<C.nodes<<'\n';
    out.close();assert(out);
}
