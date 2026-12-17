// Check the compressed row equations for ten separate alternating squares.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Word=uint64_t;
using Bits=uint32_t;
static constexpr int n=10, d=1036, nw=(d+63)/64;
struct Set{
    Word a[nw];
    bool apply(const Set& p,const Set& q){
        Word any=0;
        for(int i=0;i<nw;i++)any|=(a[i]=p.a[i]&q.a[i]);
        return any;
    }
};
struct Row{Bits y,x;};
int polarity(int i){return i<10?1:-1;}
struct Extension{
    Bits g[n];
    Row rows[n][d];
    vector<Set> valid[n][n];
    Set current[n+1][n],order[n][16];
    int selected[n];
    bool hit=false;Word nodes[n+1]{},attempts[n+1]{};
    bool fit(int i,int j,Row a,Row b){
        bool v=g[i]>>j&1,red=a.y>>j&1;
        if(red!=bool(b.y>>i&1))return false;
        Bits both=g[i]&g[j];
        int rhs=3+int(popcount(both))-2*int(popcount((a.y^b.y)&both));
        if(v&&polarity(i)==polarity(j)){
            int sg=red?-1:1;
            rhs-=sg*polarity(i);
            if(sg==-polarity(i)){
                if(red?((a.x&b.x)||(a.y&b.y&both)):(((a.x|b.x)&31)!=31||((a.y|b.y)&both)!=both))return false;
            }
        }
        return popcount(a.x^b.x)==rhs;
    }
    void init(){
        for(int i=0;i<n;i++){
            assert(popcount(g[i])==8 && !(g[i]>>i&1));
            int p=0;
            for(Bits y=g[i];;y=(y-1)&g[i]){
                for(Bits x=0;x<32;x++)if(2*popcount(y)+popcount(x)==(i<10?10:11)){
                    assert(p<d);
                    rows[i][p]={y,x};current[0][i].a[p/64]|=Word(1)<<(p%64);
                    for(Bits q=0;q<16;q++)if(!(q&~x&(x>>1)))order[i][q].a[p/64]|=Word(1)<<(p%64);
                    p++;
                }
                if(y==0)break;
            }
            assert(p==d);
        }
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            assert((g[i]>>j&1)==(g[j]>>i&1));
            auto &t=valid[i][j];t.resize(d);
            for(int a=0;a<d;a++)for(int b=0;b<d;b++)
                if(fit(i,j,rows[i][a],rows[j][b]))t[a].a[b/64]|=Word(1)<<(b%64);
        }
    }
    void walk(int i,Bits ties){
        ++nodes[i];
        if(i==n){
            hit=true;return;
        }
        for(int z=0;z<nw;z++){
            Word left=current[i][i].a[z]&order[i][ties].a[z];
            while(left){
                int p=64*z+countr_zero(left);left&=left-1;
                ++attempts[i];selected[i]=p;
                if(i==3&&attempts[i]%100000000==0)cerr<<"processed "<<attempts[i]<<endl;
                Bits u=rows[i][p].x;
                int j=i+1;
                for(;j<n;j++)if(!current[i+1][j].apply(current[i][j],valid[i][j][p]))break;
                if(j==n)walk(i+1,ties&~(u^(u>>1)));
                if(hit)return;
            }
        }
    }
};
int main(){
    int open=0;
    for(int t=0;t<2;t++)for(int b=0;b<64;b++){
        int dest[2][5]={{1,2,3,4,0},{1,0,3,4,2}};
        auto h=new Extension{};
        for(int i=0;i<10;i++){
            int a=i/2;
            Bits r=(1<<(i^1))|(1<<(10+i))|(3<<(10+2*dest[t][a]));
            for(int j=0;j<5;j++)if(j!=a){
                int v=min(j,a), w=max(j,a);
                int flip=(v==0?0:(b>>((w-1)*(w-2)/2+v-1)&1));
                r|=1<<(2*j+((i%2)^flip));
            }
            h->g[i]=r;
        }
        h->init();h->walk(0,15);
        Word calls=0,attempted=0;
        for(int i=0;i<=n;i++){calls+=h->nodes[i];attempted+=h->attempts[i];}
        open+=h->hit;
        cout<<t<<" "<<b<<" "<<calls<<" "<<attempted<<" "<<h->hit<<endl;
        delete h;
    }
    if(open){cout<<"OPEN "<<open<<endl;return 1;}
    cout<<"VERIFIED 128 systems"<<endl;
}
