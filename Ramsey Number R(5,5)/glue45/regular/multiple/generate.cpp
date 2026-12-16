// Self-contained certificate generator, C++20. The verifier uses only integer arithmetic.
// Positive floating pivots NEVER rule out a branch. A signed integral witness is required.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <thread>
#include <mutex>
#include <string>
#include <atomic>
#include <sstream>
#include <cassert>
using namespace std;
using U = uint32_t;
using I = int64_t;
constexpr U bit(int j){return U(1)<<j;}

struct Graph{
    U a[21]{};
    int n=0;
    void put(U mask){
        a[n]=mask;
        for(int j=0;j<n;j++)a[j]|=((mask>>j)&1)<<n;
        n++;
    }
    void pop(){
        --n;
        for(int j=0;j<n;j++)a[j]&=bit(n)-1;
    }
    template<int size,bool red> bool clique(U set)const{
        if constexpr(size==1){return set!=0;}
        else {
            while(set){
                int v=countr_zero(set);set&=set-1;
                if(clique<size-1,red>(set&(red?a[v]:~a[v])))return true;
            }
            return false;
        }
    }
    bool appendable(U mask)const{
        return !clique<3,true>(mask)&&!clique<4,false>((bit(n)-1)^mask);
    }
};
I low(I s,int r){
    if(!r){if(s)throw logic_error("zero block");return 0;}
    I q=s/r,k=s%r;
    if(k<0){k+=r;q--;}
    return r*q*q+(2*q+1)*k;
}
struct Cut {
    const Graph& s;
    int r,n,t[21]{},b[21]{};
    int v[21]{};
    Cut(const Graph& g):s(g),r(21-g.n),n(g.n){
        for(int i=0;i<n;i++){
            t[i]=10-(i>=11)-popcount(g.a[i]);
            b[i]=popcount(g.a[i]&2047u);
        }
    }
    bool legal()const{
        for(int i=0;i<n;i++)if(t[i]<0||t[i]>r)return false;
        return true;
    }
    bool refutes()const{
        I sum=0,qq=0,B=0,T=0,z=0;
        for(int i=0;i<n;i++){
            I x=v[i],y=0;
            for(U m=s.a[i];m;m&=m-1)y+=v[countr_zero(m)];
            sum+=x;if(i>=11)qq+=x;
            B+=b[i]*x;T+=t[i]*x;
            z+=11*x*x-y*(y+x);
        }
        z+=10*sum*sum-qq*qq;
        return z<low(T,r)+low(B,11)+low(11*sum-B,11);
    }
    bool find(){
        double L[21][21],x[21];
        for(int i=0;i<n;i++){
            for(int j=0;j<=i;j++){
                int h=11*(i==j)+10-int(s.a[i]>>j&1)-popcount(s.a[i]&s.a[j])-int(j>=11);
                double a=h-(b[i]*b[j]+(11-b[i])*(11-b[j]))/11.;
                if(r)a-=t[i]*t[j]/double(r);
                for(int k=0;k<j;k++)a-=L[i][k]*L[j][k];
                if(i!=j)L[i][j]=a/L[j][j];
                else if(a>=-1e-8)L[i][i]=sqrt(a+1.1e-8);
                else{
                    x[i]=1;double sc=1;
                    for(int k=i-1;k>=0;k--){
                        double h0=0;
                        for(int l=k+1;l<=i;l++)h0+=L[l][k]*x[l];
                        x[k]=-h0/L[k][k];sc=max(sc,abs(x[k]));
                    }
                    for(int z:{1,2,3,4,5,7,11,15,31,63,127,255,511,1023,4095,16383,32767}){
                        for(int k=0;k<=i;k++)v[k]=int(round(x[k]*(z/sc)));
                        if(refutes())return true;
                    }
                    return false;
                }
            }
        }
        return false;
    }
};

using Perm=array<int,10>;
struct Pattern{
    U a[10]{},stabilized[10]{};
    int delta[10]{};
    void automorphisms(Perm &p,U rem,int k=0){
        if(k==10){
            for(int j=0;j<10;j++)if(p[j]!=j){
                stabilized[p[j]]|=bit(j);
                break;
            }
            return;
        }
        for(U z=rem;z;z&=z-1){
            int i=countr_zero(z);
            if(delta[k]!=delta[i])continue;
            bool ok=true;
            for(int j=0;j<k;j++)if(((a[k]>>j)^(a[i]>>p[j]))&1){ok=false;break;}
            if(ok){p[k]=i;automorphisms(p,rem^bit(i),k+1);}
        }
    }
    void prep(){
        for(int i=0;i<10;i++)delta[i]=popcount(a[i]);
        Perm p{};automorphisms(p,1023);
    }
};
struct Totals{
    I hits[11]{},rejected[11]{},pairs=0;
    void add(const Totals& b){
        pairs+=b.pairs;
        for(int i=0;i<11;i++){hits[i]+=b.hits[i];rejected[i]+=b.rejected[i];}
    }
    void show()const{
        I all=0,w=0;
        for(int i=0;i<11;i++){
            cerr<<i<<" "<<hits[i]<<" "<<rejected[i]<<"\n";
            all+=hits[i];w+=rejected[i];
        }
        cerr<<pairs<<" roots "<<all<<" visits "<<w<<" cuts\n";
    }
};
struct Search{
    const Pattern &p;
    Graph g;
    vector<char>& out;
    Totals &stats;
    vector<U> masks[5];
    U T[10]{};
    Search(const Pattern& pattern,Graph d,vector<char>& output,Totals& stat):
        p(pattern),g(d),out(output),stats(stat){
        stats.pairs++;
        for(U z=0;z<2048;z++){
            int degree=9-popcount(z);
            if(degree>=2&&degree<=4&&!g.clique<3,true>(z))masks[degree].push_back(z);
        }
    }
    void emit(const Cut& c){
        int b=1;
        for(int i=0;i<c.n;i++)b=max(b,int(bit_width(U(abs(c.v[i]))))+1);
        if(b>16)throw logic_error("magnitude");
        out.push_back(char(b));
        U acc=0;int used=0;
        for(int j=0;j<c.n;j++){
            acc|=(U(c.v[j])&(bit(b)-1))<<used;used+=b;
            while(used>=8){out.push_back(char(acc&255));acc>>=8;used-=8;}
        }
        if(used)out.push_back(char(acc));
    }

    // Bound each already exposed edge via the number of triangles through
    // the corresponding edge in this 22-vertex neighbourhood.
    bool link(int i,int n)const{
        int d=p.delta[i];
        U active=p.a[i]&(bit(n)-1);
        int left=d-popcount(active);
        int twice=d==2,four=d==4;
        int e=d;
        for(U z=active;z;z&=z-1){
            int k=popcount(T[i]&T[countr_zero(z)]);
            if(k<1||k>3)return false;
            twice+=k==1;four+=k==3;e+=k;
        }
        int internal=0;
        for(U z=T[i];z;z&=z-1){
            int j=countr_zero(z);
            int r=popcount(T[i]&g.a[j]);
            internal+=r;
            r+=popcount(active&(g.a[j]>>11));
            if(r+left<2||r>4)return false;
            twice+=r+left==2;
            four+=r==4;
        }
        e+=internal/2;
        return e+3*left>=15+(twice+four>0);
    }
    bool pairs(int k,U w)const{
        for(U z=w;z;z&=z-1){
            int i=countr_zero(z);
            for(U u=(z&(z-1))&g.a[i];u;u&=u-1){
                if(popcount(g.a[i]&g.a[countr_zero(u)])>4)return false;
            }
        }
        if(!link(k,k+1))return false;
        for(U z=p.a[k]&(bit(k)-1);z;z&=z-1)
            if(!link(countr_zero(z),k+1))return false;
        return true;
    }
    void visit(int k=0){
        Cut cut(g);
        if(!cut.legal())return;
        stats.hits[k]++;
        if(cut.find()){emit(cut);stats.rejected[k]++;return;}
        if(k==10){
            for(U x:g.a)cerr<<x<<" ";
            cerr<<endl;throw runtime_error("unrefuted neighbourhood");
        }
        out.push_back(0);
        U must=0,avoid=0,start=0;
        for(int i=0;i<11;i++){
            if(cut.t[i]==10-k)must|=bit(i);
            if(!cut.t[i])avoid|=bit(i);
        }
        for(U z=p.stabilized[k];z;z&=z-1)start=max(start,T[countr_zero(z)]);
        U prev=(p.a[k]&(bit(k)-1))<<11;
        for(U w:masks[p.delta[k]]){
            if(w<start||(must&~w)||(w&avoid))continue;
            if(!g.appendable(prev|w))continue;
            g.put(prev|w);T[k]=w;
            if(pairs(k,w))visit(k+1);
            g.pop();
        }
    }
};
int main(int argc,char **argv){
    if(argc!=5){cerr<<"generate basename workers first-index end-index (0 = all)\n";return 2;}
    string stem=argv[1];ifstream input(stem+".rows");
    int r,e;if(!(input>>r>>e))return 2;
    vector<Pattern> c;vector<Graph> d;char flag;
    while(input>>flag){
        if(flag=='C'){
            Pattern s;for(auto &v:s.a)input>>v;
            s.prep();c.push_back(s);
        }else if(flag=='D'){
            Graph s;s.n=11;
            for(int i=0;i<11;i++)input>>s.a[i];
            d.push_back(s);
        }else return 2;
    }
    int workers=atoi(argv[2]),a=atoi(argv[3]),b=atoi(argv[4]);
    if(b<=0)b=int(d.size());
    assert(a>=0&&b<=int(d.size())&&a<b&&workers>0);
    // Disjoint contiguous pieces of the proof. Concatenate in index order.
    mutex lock;Totals all;vector<thread> ts;
    for(int proc=0;proc<workers;proc++)ts.emplace_back([&,proc](){
        int lo=a+(b-a)*proc/workers,hi=a+(b-a)*(proc+1)/workers;
        Totals here;vector<char> bytes;
        ofstream file(stem+"."+to_string(lo)+".proof",ios::binary);
        file.exceptions(ios::badbit|ios::failbit);
        I size=0;
        for(int j=lo;j<hi;j++){
            bytes.clear();
            for(auto &pattern:c){
                Search s(pattern,d[j],bytes,here);s.visit();
            }
            file.write(bytes.data(),bytes.size());size+=bytes.size();
            if((j-lo)%250==249){
                lock_guard<mutex> g(lock);
                cerr<<"worker "<<proc<<" reached "<<(j+1)<<" of "<<hi<<" bytes "<<size<<endl;
            }
        }
        file.close();
        lock_guard<mutex> g(lock);all.add(here);
        cerr<<"piece "<<lo<<" "<<hi<<" "<<size<<endl;
    });
    for(auto &t:ts)t.join();
    all.show();
    cerr<<"elapsed "<<clock()/double(CLOCKS_PER_SEC)<<endl;
}
