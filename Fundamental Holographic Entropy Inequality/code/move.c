/* Unrestricted local count repair, moving two units per step. Heuristic only. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <time.h>
#include <string.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t mask;
typedef struct {int u,v,d;} Edge;
typedef struct {int v,i;} Near;
typedef struct {
    int N,M,W,nb,total,seed,turn,sw;
    Edge *E;
    short *Y,*cap,*g,*cost;
    Near *adj;
    int *off,*active,*ix,*age,*freeze;
} Solver;
typedef struct {int x,i,j,a,b,score,ties;} cand;
static inline unsigned next(Solver*s){
    unsigned x=(unsigned)s->seed;
    x^=x<<13;x^=x>>17;x^=x<<5;return (unsigned)(s->seed=x);
}
static inline int penalty(mask b,const int *weight){
    int score=0;while(b){int i=__builtin_ctzll(b);b&=b-1;score+=weight[i];}
    return score;
}
static int eval(Solver*s,int j){
    Edge e=s->E[j];
    short *x=s->Y+s->W*e.u,*y=s->Y+s->W*e.v;
    int a=-e.d;
    for(int r=0;r<s->W;r++)a+=abs(x[r]-y[r]);
    return (a+1)>>1;
}
static inline void change(Solver*s,int j){
    int u=s->g[j],t=eval(s,j);
    if(u==t)return;
    s->g[j]=t;
    if(u>0)s->total-=u;
    if(t>0)s->total+=t;
    if(u<=0&&t>0){s->ix[j]=s->nb;s->active[s->nb++]=j;}
    if(u>0&&t<=0){
        int i=s->ix[j],z=s->active[--s->nb];s->ix[z]=i;s->active[i]=z;
    }
}
static inline void score(Solver*s,cand *best,int x,int targ,int tabu,int mode){
    if(s->freeze[x])return;
    short *a=s->Y+x*s->W,*b=s->Y+targ*s->W;
    mask bad=0,tight=0,hi[100],hi2[100];
    int cost[64],dir[100],ix[100],mode0=mode&1,t=0;
    short *nb[64];
    int k=0;
    for(int h=s->off[x];h<s->off[x+1];h++){
        Near g=s->adj[h];int gap=s->g[g.i];
        if(gap<0)continue;
        nb[k]=s->Y+s->W*g.v;
        if(gap>0)bad|=1ULL<<k;
        tight|=1ULL<<k;
        cost[k]=1+s->cost[g.i];++k;
    }
    int extra=s->turn-s->age[x]<tabu?3:0;
    for(int j=0;j<s->W;j++){
        int z=b[j]-a[j];if(!z)continue;
        int d=z<0?-1:1;
        ix[t]=j;dir[t]=d;
        mask q=0,q2=0;
        for(int u=0;u<k;u++){
            int w=(nb[u][j]-a[j])*d;
            q|=(mask)(w>=1)<<u;q2|=(mask)(w>=2)<<u;
        }
        hi[t]=q;hi2[t]=q2;
        int lim=t+(abs(z)>=2);
        for(int r=0;r<lim;r++){
            mask up=r==t?q2:q&hi[r];
            mask down=tight&~(q|hi[r]);
            int pos=penalty(down,cost),neg=penalty(up&bad,cost);
            int w=pos-neg+extra;
            if(mode0)w+=__builtin_popcountll(down)-__builtin_popcountll(up&bad);
            if(w<=best->score){
                if(w<best->score)best->ties=0;
                best->score=w;
                if(next(s)%(++best->ties)==0){
                    best->x=x;best->i=j;best->a=d;best->j=ix[r];best->b=dir[r];
                }
            }
        }
        ++t;
    }
}
API int walk_counts(int N,int M,int W,Edge*E,int *pinned,short *cap,short*initial,
                    short*out,int seed,int mode,int steps,int seconds,int *stats){
    if(W>=100)return -1;
    Solver S={0},*s=&S;
    s->N=N;s->M=M;s->W=W;s->seed=seed+1917;s->E=E;s->freeze=pinned;s->cap=cap;
    s->g=calloc(M,sizeof(short));s->cost=calloc(M,sizeof(short));
    s->Y=malloc(N*W*sizeof(short));s->active=malloc(M*sizeof(int));s->ix=malloc(M*sizeof(int));
    s->age=calloc(N,sizeof(int));s->adj=malloc(2*M*sizeof(Near));s->off=calloc(N+1,sizeof(int));
    if(!s->g||!s->cost||!s->Y||!s->active||!s->ix||!s->age||!s->adj||!s->off)return -2;
    memcpy(s->Y,initial,2*N*W);memcpy(out,initial,2*N*W);
    for(int j=0;j<M;j++){
        ++s->off[E[j].u+1];++s->off[E[j].v+1];
        change(s,j);
    }
    for(int i=0;i<N;i++){if(s->off[i+1]>63&&!pinned[i])return -3;s->off[i+1]+=s->off[i];}
    for(int j=0;j<M;j++){
        int x=E[j].u,y=E[j].v;
        s->adj[s->off[x]+s->age[x]++]=(Near){y,j};
        s->adj[s->off[y]+s->age[y]++]=(Near){x,j};
    }
    for(int i=0;i<N;i++)s->age[i]=-40;
    int best=s->total,last=0;
    stats[0]=best;stats[1]=s->nb;
    double end=clock()/(double)CLOCKS_PER_SEC+seconds;
    int n=0;
    for(int step=1;step<=steps && best;step++){
        s->turn=step;
        if(step%4096==0&&clock()/(double)CLOCKS_PER_SEC>end)break;
        int j=s->active[next(s)%s->nb];
        int x=E[j].u,y=E[j].v;
        cand t={.x=-1,.score=100000000,.ties=0};
        int tabu=(mode&2)?7:3;
        score(s,&t,x,y,tabu,mode);score(s,&t,y,x,tabu,mode);
        if(t.x<0)continue;
        if(t.score>=0){
            if(s->cost[j]<400)s->cost[j]++;
            if(t.score>0 && (next(s)&7))continue;
        }
        x=t.x;
        short *a=s->Y+x*W;
        a[t.i]+=t.a;a[t.j]+=t.b;
        s->age[x]=step;
        for(int k=s->off[x];k<s->off[x+1];k++)change(s,s->adj[k].i);
        ++n;
        if(s->total<best){
            best=s->total;last=step;memcpy(out,s->Y,2*N*W);
        }
        if(s->total>best*5+40)break;
    }
    stats[2]=best;stats[3]=last;stats[4]=s->turn;stats[5]=s->total;stats[6]=n;
    free(s->g);free(s->cost);free(s->Y);free(s->active);free(s->ix);
    free(s->age);free(s->adj);free(s->off);
    return best;
}
