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
using namespace std;
using U = uint32_t;
using I = int64_t;
constexpr U P[8]={224,208,168,84,42,21,11,7};
constexpr int order[8]={3,4,1,6,2,5,0,7};
constexpr int flip[8]={0,2,1,4,3,6,5,7};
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
struct Search{
    ofstream out;
    I roots=0,open=0,reads[9]{},closed[9]{},freq[17]{};
    U prev[8]{};
    vector<U> sets[2];
    Search(const char *path):out(path,ios::binary){
        out.exceptions(ios::badbit|ios::failbit);
        out.write("SINGLES1",8);
        for(int i=0;i<8;i++){
            if(order[i]>=5)prev[i]|=bit(12);
            for(int j=0;j<i;j++)if((P[order[i]]>>order[j])&1)prev[i]|=bit(13+j);
        }
    }
    void emit(const Cut& c){
        int b=1;
        for(int i=0;i<c.n;i++)b=max(b,int(bit_width(U(abs(c.v[i]))))+1);
        if(b>16)throw logic_error("magnitude");
        out.put(char(b));freq[b]++;
        U acc=0;int used=0;
        for(int j=0;j<c.n;j++){
            acc|=(U(c.v[j])&(bit(b)-1))<<used;used+=b;
            while(used>=8){out.put(char(acc&255));acc>>=8;used-=8;}
        }
        if(used)out.put(char(acc));
    }
    void visit(Graph &g,int k,U first=0){
        Cut cut(g);
        if(!cut.legal())return;
        reads[k]++;
        if(cut.find()){emit(cut);closed[k]++;return;}
        if(k==8){
            open++;
            cerr<<"OPEN ";
            for(int i=0;i<21;i++)cerr<<g.a[i]<<" ";
            cerr<<"\n";throw runtime_error("unproved branch");
        }
        out.put(0);
        if(k==0){
            for(auto &c:sets)c.clear();
            for(U w=1;w<2048;w++){
                int kind=6-popcount(w);
                if((kind==0||kind==1)&&g.appendable(w|(kind?bit(12):0)))
                    sets[kind].push_back(w);
            }
        }
        U yes=0,no=0;
        for(int i=0;i<11;i++){
            if(cut.t[i]==8-k)yes|=bit(i);
            if(!cut.t[i])no|=bit(i);
        }
        for(U z:sets[order[k]>=5]){
            if(k==1&&z<first)continue; // reflection of P
            if((z&no)||(yes&~z))continue;
            U row=z|prev[k];
            if(k&&!g.appendable(row))continue;
            g.put(row);visit(g,k+1,z);g.pop();
        }
    }
    void start(const Graph& d){
        Graph g=d;
        if(!g.appendable(255))return;
        g.put(255); // y
        U w=224+256+512+2048;
        if(!g.appendable(w))return;
        g.put(w);roots++;
        visit(g,0);
    }
    void print()const{
        cerr<<"seeds "<<roots<<" open "<<open<<endl;
        I tot=0,nodes=0;
        for(int i=0;i<=8;i++){
            cerr<<i<<" visits "<<reads[i]<<" witnesses "<<closed[i]<<"\n";
            tot+=closed[i];nodes+=reads[i];
        }
        cerr<<"total "<<nodes<<" cuts "<<tot<<" widths";
        for(int i=2;i<=16;i++)cerr<<" "<<i<<"="<<freq[i];
        cerr<<"\n";
    }
};
int main(int argc,char **argv){
    if(argc!=2){cerr<<"generate FILE\n";return 2;}
    Search gen(argv[1]);Graph q;
    for(int i=0;i<8;i++)q.put(P[i]&(bit(i)-1));
    array<U,256> f{};
    vector<U> masks[3];
    for(U i=0;i<256;i++){
        for(int j=0;j<8;j++)if(i>>j&1)f[i]|=bit(flip[j]);
        if(q.clique<3,false>(255^i))continue;
        for(int j=0;j<3;j++)if(popcount(i)+j>=3&&popcount(i)+j<=6)masks[j].push_back(i);
    }
    I canonical=0;
    for(U h=0;h<8;h++){
        U a=h&1,b=h>>1&1,c=h>>2&1;
        for(U i:masks[a+b])for(U j:masks[a+c])for(U k:masks[b+c]){
            if(popcount(i)+popcount(j)+popcount(k)+popcount(h)!=14)continue;
            using Key=array<U,5>;
            Key v={i,j,k,b,c};
            if(v>Key{j,i,k,c,b}||v>Key{f[i],f[j],f[k],b,c}||v>Key{f[j],f[i],f[k],c,b})continue;
            Graph d=q;
            d.put(i);d.put(j|(a<<8));d.put(k|(b<<8)|(c<<9));
            int ex=0;
            for(int p=0;p<11;p++)ex+=popcount(d.a[p])==3||popcount(d.a[p])==6;
            if(ex>1||d.clique<4,true>(2047)||d.clique<4,false>(2047))continue;
            canonical++;
            gen.start(d);
        }
    }
    gen.out.close();
    cerr<<"canonical "<<canonical<<endl;
    gen.print();cerr<<"time "<<clock()/double(CLOCKS_PER_SEC)<<endl;
    return gen.open?1:0;
}
