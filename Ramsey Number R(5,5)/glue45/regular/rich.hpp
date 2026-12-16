#pragma once
#include "window.hpp"

struct Pattern{
    Part C;
    int lowE,r=0;
    int minE(int have2)const{
        return have2?r==have2?lowE:16:r?15:lowE;
    }
    bool good(int e,int n2,int n4)const {
        return e>=minE(n2)&&n2<=r&&(e!=15||(!n2&&!n4));
    }
    int order[10]{},deg[10]{};
    u32 prev[10]{},same[10]{},common[10]{};
    using Perm=array<int,10>;
    vector<Perm> auto_group;
    void automorphisms(Perm &p,u32 rem,int i){
        if(i==10){auto_group.push_back(p);return;}
        for(u32 z=rem;z;){
            int v=take(z);if(C.d[v]!=C.d[i])continue;
            bool can=true;for(int j=0;j<i;j++)if(C.adj(i,j)!=C.adj(v,p[j])){can=false;break;}
            if(can){p[i]=v;automorphisms(p,rem^(1u<<v),i+1);}
        }
    }
    Pattern(const Part& c):C(c){
        lowE=c.e; for(int v=0;v<10;v++)r+=C.d[v]==2;Perm temp;automorphisms(temp,1023,0);
        u32 used=0;
        for(int i=0;i<10;i++){
            int pos=-1,sc=-999;
            for(int v=0;v<10;v++)if(!(used>>v&1)){
                int s=count1(used&C.r[v])*15 + count1(used&~C.r[v])*3 - C.d[v]*15;
                int d=0;for(u32 z=C.r[v];z;)d+=C.d[take(z)];
                s-=d-3*C.d[v]; if(C.d[v]==2)s+=90;
                for(u32 z=used&C.r[v];z;){
                    int t=take(z);
                    if(count1(used&C.r[t])==C.d[t]-1)s+=24;
                }
                if(s>sc){sc=s;pos=v;}
            }
            order[i]=pos;used|=1u<<pos;
            deg[i]=C.d[pos];
            for(int j=0;j<i;j++)if(C.adj(pos,order[j]))prev[i]|=1u<<j;
            for(int j=0;j<i;j++){
                for(auto &a:auto_group){
                    if(a[order[j]]!=pos)continue;
                    bool valid=true;
                    for(int k=0;k<j;k++)if(a[order[k]]!=order[k])valid=false;
                    if(valid){same[i]|=1u<<j;break;}
                }
            }
        }
    }
};
vector<Pattern> patterns(){
    vector<Pattern> v;
    for(auto &c:readC()){
        Gram g(c);if(c.md>=2&&g.allgap()>=0&&g.psd())v.emplace_back(c);
    }
    return v;
}
struct Metrics{
    u64 pairs=0,visits=0,failures=0,nodes[11]{},attempts[11]{},wtests[11]{};
    u64 ready=0,admitted=0,aborted=0;
    Metrics& operator+=(const Metrics&a){
        pairs+=a.pairs;visits+=a.visits;failures+=a.failures;ready+=a.ready;admitted+=a.admitted;aborted+=a.aborted;
        for(int i=0;i<=10;i++)nodes[i]+=a.nodes[i],attempts[i]+=a.attempts[i],wtests[i]+=a.wtests[i];
        return *this;
    }
};
ostream& operator<<(ostream& os,const Metrics &m){
    os<<"pairs "<<m.pairs<<" visits "<<m.visits<<" complete "<<m.ready<<" accepted "<<m.admitted<<" capped "<<m.aborted<<endl;
    for(int i=0;i<=10;i++)os<<i<<" "<<m.nodes[i]<<" "<<m.attempts[i]<<" "<<m.wtests[i]<<endl;
    return os;
}
struct DFS{
    const Part &d;
    const Pattern &p;
    const Options &op;
    const Subsets &test;
    Window window[11];
    u32 row[10]{};
    u32 blueC[10]{},redC[10]{};
    u64 cap;
    Metrics m;
    bool stop=false;
    int level;
    DFS(const Part &d,const Pattern &p,const Options &o,u64 cap,int level):d(d),p(p),op(o),test(o.test),cap(cap),level(level){
        window[0]=op.root;
    }
    bool full()const{
        for(int i=0;i<21;i++){
            auto &w=window[10];
            u32 s=w.g[i];
            if(i>=11)s|=1u<<21; // centre x
            assert(count1(s)==10);
            int e=0,ss=0,twos=0,fours=0;
            for(u32 v=s;v;){
                int j=take(v);u32 y=j==21?1023u<<11:w.g[j]|(j>=11?1u<<21:0u);
                int k=count1(s&y);e+=k;ss+=k*k;
                if(k<2||k>4)return false;
                twos+=k==2;fours+=k==4;
            }
            if(!p.good(e/2,twos,fours))return false;
        }
        return true;
    }
    bool link(int i,u32 w,u32 already)const{
        int deg=p.deg[i],free=deg-count1(already),twos=deg==2,fours=deg==4;
        int edges=deg,peak=0;
        u32 rows[4];int nrow=0;
        for(u32 z=already;z;){
            int v=take(z);u32 A=w&row[v]; int a=count1(A);
            if(!a)return false;
            twos+=a==1;fours+=a==3;
            edges+=a;rows[nrow++]=A;
        }
        int base=0;
        for(u32 z=w;z;){
            int j=take(z);int a=count1(w&d.r[j]);base+=a;
            for(int m=0;m<nrow;m++)a+=(rows[m]>>j)&1;
            if(a>4||a+free<2)return false;
            twos+=a+free==2;
            fours+=a==4;
        }
        edges+=base/2;
        if(twos>p.r||edges+3*free<p.minE(twos))return false;
        if(!free&&!p.good(edges,twos,fours))return false;
        return true;
    }
    bool dd(const Window &cur,u32 w)const{
        for(u32 a=w;a;){
            int v=take(a);
            for(u32 b=d.r[v]&a;b;){
                if(count1(cur.g[v]&cur.g[take(b)])>=4)return false;
            }
        }
        return true;
    }
    void run(int k=0){
        if(m.visits>=cap){stop=true;m.aborted=1;return;}
        m.visits++;m.nodes[k]++;
        if(k==10){m.ready++;if(full())m.admitted++;return;}
        const Window &cur=window[k];Window &next=window[k+1];
        const int d0=p.deg[k];
        u32 must=0,never=0,start=0;
        for(int i=0;i<11;i++){
            if(cur.t[i]==10-k)must|=1u<<i;
            if(cur.t[i]==0)never|=1u<<i;
        }
        if(count1(must)>9-d0||count1(never)>2+d0)return;
        for(u32 u=p.same[k];u;)start=max(start,row[take(u)]);
        for(u32 w:op.choices[d0]){
            if(w<start||(must&~w)||(never&w))continue;
            m.attempts[k]++;
            bool bad=false;
            for(u32 a=p.prev[k];a;){
                int j=take(a);if(test.re[w&row[j]]){bad=true;break;}
            }
            if(bad)continue;
            u32 opposite=low(k)^p.prev[k];
            for(u32 a=opposite;a&&!bad;){
                int j=take(a);u32 y=2047^(w|row[j]);
                if(test.nt[y]){bad=true;break;}
                for(u32 b=a&~redC[j];b;){
                    int h=take(b);u32 z=y&~row[h];if(!z)continue;
                    if(test.ne[z]){bad=true;break;}
                    for(u32 t=b&~(redC[j]|redC[h]);t;)if(z&~row[take(t)]){bad=true;break;}
                }
            }
            if(bad)continue;
            row[k]=w;
            if(!link(k,w,p.prev[k]))continue;
            for(u32 set=p.prev[k];set;){
                int v=take(set);
                if(!link(v,row[v],(redC[v]&u32(low(k)))|(1u<<k))){bad=true;break;}
            }
            if(bad||!dd(cur,w))continue;
            m.wtests[k]++;
            if(!cur.feasible(w|(p.prev[k]<<11),d0-count1(p.prev[k]),&next))continue;
            row[k]=w;
            redC[k]=p.prev[k];
            for(int j=0;j<k;j++)redC[j]=(redC[j]&u32(low(k)))|(((p.prev[k]>>j)&1)<<k);
            run(k+1);
            if(stop)return;
        }
    }
};
