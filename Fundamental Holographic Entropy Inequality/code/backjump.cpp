/* Finite-domain search with causal explanations. A table is checked separately. */
#include <cstdint>
#include <vector>
#include <algorithm>
#include <ctime>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
using std::vector;
using u64 = uint64_t;
struct word {
    u64 a,b,c,d;
    inline int dist(const word& y) const {
        return __builtin_popcountll(a^y.a)+__builtin_popcountll(b^y.b)+
               __builtin_popcountll(c^y.c)+__builtin_popcountll(d^y.d);
    }
};
struct edge{int a,b,d;};
struct nb{int id,d;};
struct cause {int v,w;}; // v>=0 neighbor; -1 decision; -2 nogood
struct decision {int x,c,trail,scan,reasons;};
struct step { int x,c; };
struct solver {
    int n,m;
    const edge *E;
    const word *P;
    const int *s,*cnt,*pref,*order;
    vector<int> c,dom,loc,inq,flag,mark,dep,log,activity;
    vector<cause> why;
    vector<step> trail;vector<decision> stack;
    vector<vector<nb>> adj;
    int epoch=0,mode;
    vector<int> q;
    unsigned rng;
    double start;
    long long visits=0;
    solver(int n,int m,int e,const edge *E,const word *P,const int *s,const int *cnt,
        const int *pref,const int *order,int mode,int seed):
        n(n),m(m),E(E),P(P),s(s),cnt(cnt),pref(pref),order(order),c(cnt,cnt+n),
        dom(m),loc(m),inq(n,0),flag(m,0),mark(n+2,0),activity(n,0),why(m),adj(n),mode(mode),rng(seed+1){
        std::iota(dom.begin(),dom.end(),0);loc=dom;
        for(int i=0;i<e;i++) {
            auto z=E[i];if(cnt[z.a]<2||cnt[z.b]<2)continue;
            adj[z.a].push_back({z.b,z.d});adj[z.b].push_back({z.a,z.d});
        }
        stack.push_back({-1,-1,0,0,0});
        trail.reserve(m);q.reserve(n);
    }
    unsigned next(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
    inline bool active(int x,int t){return loc[t]<s[x]+c[x];}
    inline void erase(int x,int t,cause r){
        int i=loc[t],j=s[x]+(--c[x]);
        loc[dom[j]]=i;loc[t]=j;std::swap(dom[i],dom[j]);
        why[t]=r;trail.push_back({x,t});
    }
    inline void queue(int x){
        if(!inq[x]){inq[x]=1;q.push_back(x);}
    }
    int propagate(){
        int h=0,f=-1;
        while(h<(int)q.size()){
            int y=q[h++];inq[y]=0;
            int ny=c[y],*B=dom.data()+s[y];
            if(!ny){f=y;break;}
            for(auto e:adj[y]){
                int x=e.id,d=e.d;int *A=dom.data()+s[x];
                int old=c[x];
                ++visits;
                int a=0;
                while(a<c[x]){
                    int t=A[a];
                    const word v=P[t];
                    int b=0;
                    if(pref && active(y,pref[y]) && v.dist(P[pref[y]])<=d){++a;continue;}
                    while(b<ny && v.dist(P[B[b]])>d)++b;
                    if(b<ny)++a;
                    else erase(x,t,{y,d});
                }
                if(c[x]<old){if(!c[x]){f=x;break;}queue(x);}
            }
            if(f>=0)break;
        }
        for(;h<(int)q.size();h++)inq[q[h]]=0;
        q.clear();return f;
    }
    void conflict(int x){
        ++epoch;dep.clear();
        vector<int> pending;
        auto add=[&](int t){if(flag[t]!=epoch){flag[t]=epoch;pending.push_back(t);}};
        auto blame=[&](int lev){if(lev>0&&mark[lev]!=epoch){mark[lev]=epoch;dep.push_back(lev);}};
        for(int t=s[x];t<s[x]+cnt[x];++t)add(t);
        while(!pending.empty()){
            int z=pending.back();pending.pop_back();
            cause r=why[z];
            if(r.v==-1){blame(r.w);continue;}
            if(r.v==-2){int p=r.w;int len=log[p++];for(int i=0;i<len;++i)blame(log[p+i]);continue;}
            int y=r.v;
            const word v=P[z];
            for(int t=s[y];t<s[y]+cnt[y];++t)if(v.dist(P[t])<=r.w)add(t);
        }
        std::sort(dep.begin(),dep.end());
    }
    void undo(int lev){
        auto d=stack[lev];
        while((int)trail.size()>d.trail){
            int v=trail.back().x;++c[v];trail.pop_back();
        }
        log.resize(d.reasons);
        stack.resize(lev);
    }
    int pick(int x){
        if(pref&&active(x,pref[x])&&(mode&1))return pref[x];
        int *A=dom.data()+s[x];
        double hi=-1e100;int select=0;
        if(mode&2)return A[next()%c[x]];
        for(int k=0;k<c[x];k++){
            int p=A[k];double score=0.;const word a=P[p];
            for(auto j:adj[x]){
                int y=j.id,d=j.d,N=c[y];if(N==1)continue;
                int count=0;int *R=dom.data()+s[y];
                for(int i=0;i<N;i++)count+=a.dist(P[R[i]])<=d;
                score+=(double)count/N;
                if((mode&4)&&pref&&active(y,pref[y]))score+=0.3*(a.dist(P[pref[y]])<=d);
            }
            score+=((mode&8)?0.9:0.001)*next()/4294967296.;
            if(score>hi){hi=score;select=p;}
        }
        return select;
    }
    int search(int limit,int maxconf,int *out){
        int f=-1,scan=0,nf=0,iterations=0;
        int nextreport=0;
        start=(double)clock()/CLOCKS_PER_SEC;
        int jumping=0;
        while(true){
            if((iterations++&31)==0){
                double t=(double)clock()/CLOCKS_PER_SEC-start;
                if(t>nextreport){
                    printf("  t %.1f trail %d scanned %d depth %d conflicts %d jump %d visits %lld\n",t,(int)trail.size(),scan,(int)stack.size()-1,nf,jumping,visits);fflush(stdout);
                    nextreport+=20;
                }
                if(t>=limit||nf>=maxconf)return 2;
            }
            if(f>=0){
                ++nf;conflict(f);
                if(dep.empty())return 3;
                int h=dep.back();dep.pop_back();
                int target=dep.empty()?0:dep.back();
                auto d=stack[h];
                jumping+=(int)stack.size()-2-target;
                scan=stack[target+1].scan;
                undo(target+1);
                if(!active(d.x,d.c))return 4;
                erase(d.x,d.c,{-2,(int)log.size()});
                log.push_back(dep.size());log.insert(log.end(),dep.begin(),dep.end());
                queue(d.x);
                f=propagate();continue;
            }
            while(scan<n&&c[order[scan]]==1)++scan;
            if(scan==n)break;
            int x=order[scan],z=pick(x);
            stack.push_back({x,z,(int)trail.size(),scan,(int)log.size()});
            int u=loc[z];
            loc[dom[s[x]]]=u;loc[z]=s[x];std::swap(dom[u],dom[s[x]]);
            for(int k=c[x]-1;k>0;--k)erase(x,dom[s[x]+k],{-1,(int)stack.size()-1});
            queue(x);
            f=propagate();
        }
        for(int i=0;i<n;i++)out[i]=dom[s[i]];
        return 0;
    }
};
extern "C" API int jump(int n,int m,int e,const edge *E,const word *P,const int *s,const int *cnt,
        const int *pref,const int *order,int mode,int seed,int limit,int maxconf,int *out){
    solver g(n,m,e,E,P,s,cnt,pref,order,mode,seed);
    return g.search(limit,maxconf,out);
}
