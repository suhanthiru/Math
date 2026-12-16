#pragma once
#include "../base.hpp"
#include <thread>
#include <mutex>
#include <atomic>
#include <functional>
#include <random>
#include <immintrin.h>
namespace Local {
struct G {
    int n=0,no=0,e=0,t=0;u32 r[13]{};int d[13]{};
    u32 all()const{return u32(low(n));}
    bool a(int i,int j)const{return (r[i]>>j)&1;}
    bool edge(u32 x)const{
        while(x){int i=take(x);if(r[i]&x)return true;}return false;
    }
    bool tri(u32 x)const{
        while(x){int i=take(x);if(edge(r[i]&x))return true;}return false;
    }
    void stats(){
        for(int i=0;i<n;i++){
            d[i]=count1(r[i]);e+=d[i];
            for(u32 x=r[i]&u32(low(i));x;)t+=count1(r[i]&r[take(x)]);
        }
        e/=2;t/=3;
    }
    int requiredTriangles(int host)const{
        int v=0;for(int i=0;i<n;i++)v+=3*d[i]*d[i]+(host-30)*d[i];
        assert(v%6==0);return v/6;
    }
};
vector<G> read(const char* file,int minsize,int maxsize,int mine=0){
    ifstream f(file);assert(f);int n;vector<G> v;
    int num[14]{};
    while(f>>n){
        G g;g.n=n;g.no=num[n]++;
        for(int i=0;i<n;i++)f>>g.r[i];
        if(n>=minsize&&n<=maxsize){
            g.stats();if(g.e>=mine)v.push_back(g);
        }
    }
    return v;
}
inline u64 omark(u32 code,int len,int deg){
    assert(deg>=2&&deg<=4&&len>=5&&len<=8);
    return (u64(3*(len-5)+deg-2)<<60)|(u64(code)<<32);
}
inline u32 insertByte(u32 word,u32 next){
    // The sequence is sorted, low byte first.
    u32 out=0;int shift=0;
    while(word&&(word&255)<next){out|=(word&255)<<shift;word>>=8;shift+=8;}
    out|=next<<shift;
    if(word)out|=word<<(shift+8);
    return out;
}
struct Table{
    unordered_set<u64> entries;
    bool member(u64 k)const{return entries.find(k)!=entries.end();}
    Table(const vector<G>& all){
        for(auto &g:all){
            for(int x=0;x<g.n;x++){
                int d=g.d[x];
                u32 A[8],B[4];int l=0,b=0;
                for(int j=0;j<g.n;j++)if(x!=j)(g.a(x,j)?B[b++]:A[l++])=j;
                assert(d>=2&&d<=4&&l>=5&&l<=8&&b==d);
                do{
                    int q=0;u32 code=0;
                    for(int i=0;i<l;i++)for(int j=0;j<i;j++)code|=u32(g.a(A[i],A[j]))<<q++;
                    u64 key=omark(code,l,d);
                    u32 contacts[4]{},word=0;
                    for(int i=0;i<d;i++){
                        for(int j=0;j<l;j++)contacts[i]|=u32(g.a(B[i],A[j]))<<j;
                        assert(contacts[i]);
                        word=insertByte(word,contacts[i]);
                    }
                    if(!entries.insert(key|word).second)continue;
                    for(int mask=0;mask<(1<<d)-1;mask++){
                        u32 part=0;
                        for(int i=0;i<d;i++)if(mask>>i&1)part=insertByte(part,contacts[i]);
                        entries.insert(key|part);
                    }
                }while(next_permutation(A,A+l));
            }
        }
    }
};
struct Pattern{
    G c;
    int order[13]{},d[13]{};u32 prev[13]{},r[13]{},lower[13]{};
    using Perm=array<int,13>;
    void aut(Perm &p,u32 rem,int k){
        if(k==c.n){
            for(int j=0;j<c.n;j++)if(p[j]!=j){lower[p[j]]|=1u<<j;break;}
            return;
        }
        for(u32 z=rem;z;){
            int v=take(z);
            if(d[v]!=d[k])continue;
            bool ok=true;
            for(int i=0;i<k;i++)if(((r[v]>>p[i])^(r[k]>>i))&1){ok=false;break;}
            if(ok){p[k]=v;aut(p,rem^(1u<<v),k+1);}
        }
    }
    Pattern(const G& a):c(a){
        u32 todo=c.all();
        for(int k=0;k<c.n;k++){
            int best=-999,v=-1;
            for(u32 z=todo;z;){
                int j=take(z);int score=40*count1(c.r[j]&~todo)-9*c.d[j];
                for(u32 b=c.r[j]&~todo;b;){
                    int q=take(b);score+=count1(c.r[q]&todo)==1?50:0;
                }
                if(score>best)best=score,v=j;
            }
            todo^=1u<<v;order[k]=v;d[k]=c.d[v];
            for(int j=0;j<k;j++)if(c.a(v,order[j])){
                r[j]|=1u<<k;prev[k]|=1u<<j;
            }
            r[k]=prev[k];
        }
        Perm p;aut(p,c.all(),0);
    }
};
struct Options{
    u8 blue3[1024]{},blue2[1024]{};
    vector<u32> row[5];
    u64 key[5][1024]{};
    void setup(const Table& table,const G &d,int maxDeg){
        for(auto &q:row)q.clear();
        for(u32 w=1;w<=d.all();w++){
            u32 v=w&(w-1);int j=countr_zero(w);
            u32 m=v&~d.r[j];
            blue2[w]=blue2[v]||bool(m);
            blue3[w]=blue3[v]||blue2[m];
            int len=count1(w);
            if(len<5||len>8||d.tri(w))continue;
            int shift=0;u32 code=0;
            u32 s=w;
            while(s){int i=take(s);code|=_pext_u32(d.r[i],w&u32(low(i)))<<shift;shift+=count1(w&u32(low(i)));}
            for(int t=2;t<=4;t++){
                if(len+1+t<10||len+1+t>maxDeg)continue;
                u64 k=omark(code,len,t);
                if(table.member(k)){row[t].push_back(w);key[t][w]=k;}
            }
        }
    }
};
struct Stats{
    u64 cases=0,nodes[14]{},tests[14]{},open=0,full=0,cap=0;
    u64 n()const{return accumulate(nodes,nodes+14,0ull);}
    void add(const Stats& b){
        cases+=b.cases;open+=b.open;full+=b.full;cap+=b.cap;
        for(int i=0;i<14;i++)nodes[i]+=b.nodes[i],tests[i]+=b.tests[i];
    }
    void show()const{
        cout<<"cases "<<cases<<" nodes "<<n()<<" full "<<full<<" open "<<open<<" cap "<<cap<<endl;
        for(int k=0;k<14;k++)if(nodes[k]||tests[k])cout<<k<<" "<<nodes[k]<<" "<<tests[k]<<"\n";
    }
};
struct DFS {
    const Table &table;
    const Pattern &p;
    const G &d;
    const Options &opt;
    int minM;
    u32 row[13]{},cols[10]{},word[13]{};
    Stats st;
    int n;
    u64 cap;
    bool stop=false;
    DFS(const Table &t,const Pattern &b,const G &d,const Options&o,int m,u64 limit):
        table(t),p(b),d(d),opt(o),minM(m),n(p.c.n),cap(limit){}
    bool check_node(int i,u32 v,int k)const{
        // t for every exposed D edge in this row may not exceed 4.
        for(u32 s=v;s;){
            int j=take(s);
            for(u32 z=d.r[j]&s;z;){
                int q=take(z);
                if(count1(d.r[j]&d.r[q])+count1(cols[j]&cols[q])>=4)return false;
            }
        }
        return true;
    }
    bool finalcheck()const{
        for(int j=0;j<d.n;j++){
            int m=0;
            for(u32 a=d.r[j];a;){
                int u=take(a);m+=count1(d.r[j]&d.r[u])+count1(cols[j]&cols[u]);
            }
            for(u32 a=cols[j];a;){
                int u=take(a);m+=count1(row[u]&d.r[j])+count1(p.r[u]&cols[j]);
            }
            if(m<2*minM)return false;
        }
        return true;
    }
    void run(int k,int remaining){
        if(stop)return;
        if(++st.nodes[k]>cap){stop=true;st.cap=1;return;}
        if(k==n){
            st.full++;if(finalcheck()){st.open++;stop=true;}
            return;
        }
        u32 need=0,avoid=0,start=0;
        for(int j=0;j<d.n;j++){
            int a=d.d[j]+count1(cols[j]);
            if(a>n||a+n-k<10)return;
            if(a+n-k==10)need|=1u<<j;
            if(a==n)avoid|=1u<<j;
        }
        for(u32 z=p.lower[k];z;)start=max(start,row[take(z)]);
        int deg=p.d[k];
        for(u32 w:opt.row[deg]){
            if(w<start||(need&~w)||(avoid&w))continue;
            int extra=count1(w)+deg-9;
            if(extra>remaining)continue;
            st.tests[k]++;
            bool bad=false;
            u32 own=0,update[13];
            for(u32 s=p.prev[k];s;){
                int i=take(s);
                if(!(row[i]&w)){bad=true;break;}
                update[i]=insertByte(word[i],_pext_u32(w,row[i]));
                if(!table.member(opt.key[p.d[i]][row[i]]|update[i])){bad=true;break;}
                own=insertByte(own,_pext_u32(row[i],w));
            }
            if(bad||!table.member(opt.key[deg][w]|own))continue;
            for(u32 s=u32(low(k))^p.prev[k];s&&!bad;){
                int i=take(s);u32 A=d.all()&~(row[i]|w);
                if(opt.blue3[A]){bad=true;break;}
                for(u32 u=s&~p.r[i];u&&!bad;){
                    int b=take(u);u32 B=A&~row[b];
                    if(opt.blue2[B]){bad=true;break;}
                    for(u32 z=u&~(p.r[i]|p.r[b]);z;)if(B&~row[take(z)]){bad=true;break;}
                }
            }
            if(bad||!check_node(k,w,k))continue;
            row[k]=w;word[k]=own;
            for(u32 z=p.prev[k];z;){int i=take(z);swap(word[i],update[i]);}
            for(u32 z=w;z;)cols[take(z)]|=1u<<k;
            run(k+1,remaining-extra);
            for(u32 z=w;z;)cols[take(z)]^=1u<<k;
            for(u32 z=p.prev[k];z;){int i=take(z);word[i]=update[i];}
            if(stop)return;
        }
    }
};
}
