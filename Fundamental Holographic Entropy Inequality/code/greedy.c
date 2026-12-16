/* Exploratory list homomorphism heuristic. A successful table is always
   checked separately. This search does NOT certify nonexistence. */
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "arc.c"

typedef struct { int u,sz,prev,dep; } rec;
typedef struct { int u, head,chosen,scan; } choice;
typedef struct { int start,stop; } slice;
typedef struct { int adj, d; } neighbor;
typedef struct {
 int N,B,mode,steps,budget,tt,base,depth,stops,limit,maxdepth,rem,initial;
 int *start,*D,*C,*id,*adj,*q,*in,*order,*pref,*global,*last,*mark,*rstart,*rnei;
 int qsize, epoch, head;
 const label *P;
 neighbor *next;
 rec *log;
 choice *stack;
 unsigned int state;
 long long visits;
 double deadline;
} engine;
static unsigned int rnd(engine *g){
    unsigned int x=g->state;
    x^=x<<13;x^=x>>17;x^=x<<5;
    return g->state=x;
}
static void change(engine *g,int x,int sz,int dep){
    if (sz>=g->C[x])return;
    int prev=g->last[x];
    if(g->tt>=g->limit){g->stops=1;return;}
    g->log[++g->tt]=(rec){x,g->C[x],prev,dep};
    g->last[x]=g->tt;
    g->rem-=g->C[x]-sz;
    g->C[x]=sz;
    if(!g->in[x]){
        g->in[x]=1;
        int j=g->head+g->qsize++;
        g->q[j>=g->N?j-g->N:j]=x;
    }
}
static void undo(engine *g,int tt){
    for(int i=0;i<g->qsize;i++)g->in[g->q[(i+g->head)%g->N]]=0;
    g->qsize=0;g->head=0;
    while (g->tt>tt){
        rec h=g->log[g->tt--];
        g->last[h.u]=h.prev;
        g->rem+=h.sz-g->C[h.u];
        g->C[h.u]=h.sz;
    }
}
static int revise(engine *g,int x,int y,int d,int epoch){
    int *a=g->D+g->start[x],*b=g->D+g->start[y];
    int n=g->C[x],m=g->C[y],p=0;
    const label *P=g->P;
    if(d==1&&epoch>0){
        for(int i=0;i<n;i++)if(g->mark[a[i]]==epoch){
            int z=a[p];a[p++]=a[i];a[i]=z;
        }
    }else{
        for(int i=0;i<n;i++){
            for(int j=0;j<m;j++){
                if(dist(P[a[i]],P[b[j]])<=d){
                    int z=a[p];a[p++]=a[i];a[i]=z;
                    break;
                }
            }
        }
    }
    if(p<n) {
        int dep=g->log[g->last[y]].dep;
        int a0=g->log[g->last[x]].dep;
        change(g,x,p,dep>a0?dep:a0);
    }
    return p;
}
static int spread(engine *g){
    while(g->qsize && !g->stops){
        int y;
        if(g->mode&16){
            y=g->q[g->head++];--g->qsize;
            if(g->head==g->N)g->head=0;
        }else y=g->q[--g->qsize];
        g->in[y]=0;
        int m=g->C[y];
        if(!m)return y;
        int epoch=0;
        if(g->rstart && m>=3){
            epoch=++g->epoch;
            int *b=g->D+g->start[y];
            for(int i=0;i<m;i++){
                for(int j=g->rstart[b[i]];j<g->rstart[b[i]+1];j++)g->mark[g->rnei[j]]=epoch;
            }
        }
        for(int k=g->adj[y];k<g->adj[y+1];k++){
            int x=g->next[k].adj,d=g->next[k].d;
            ++g->visits;
            if(!revise(g,x,y,d,epoch))return x;
        }
    }
    return -1;
}
static int pick(engine *g,int x){
    int n=g->C[x],*a=g->D+g->start[x],best=0;
    double high=-1e90;
    if(n==1)return 0;
    if(g->mode==0)return rnd(g)%n;
    int ns=n<50?n:50;
    for(int i=0;i<ns;i++){
        int pos=n==ns?i:rnd(g)%n;
        int y=a[pos];
        double score=0.;
        if(g->mode&1){
            for(int j=g->adj[x];j<g->adj[x+1];j++){
                int z=g->next[j].adj,d=g->next[j].d;
                int nb=g->C[z],*b=g->D+g->start[z];
                if(nb==1)continue;
                int hits=0;
                for(int w=0;w<nb;w++)hits+=dist(g->P[y],g->P[b[w]])<=d;
                score+=(double)hits/nb;
            }
        }
        if((g->mode&2)&&g->pref)score+=g->pref[x]==y?100.:0.;
        if((g->mode&4)&&g->global)score+=(double)g->global[y]/100000.;
        score+=(g->mode&8?0.8:0.001)*(double)rnd(g)/4294967296.;
        if(score>high){best=pos;high=score;}
    }
    return best;
}
EXPORT int search(int N,int M,int ne,const edge *E,const label *P,const int *start,const int *C0,int *D,
                  int *order,int*pref,int*global,int*rs,int*rn,int *out,
                  int mode,int seed,int budget,int maxlog,int seconds,int*stats){
    engine mem={0},*g=&mem;
    g->N=N;g->P=P;g->mode=mode;g->budget=budget;g->order=order;
    g->pref=pref;g->global=global;g->rstart=rs;g->rnei=rn;
    g->state=(unsigned)seed+1;g->D=D;g->start=(int*)start;g->limit=maxlog;
    g->deadline=(double)clock()/CLOCKS_PER_SEC+seconds;
    g->C=calloc(N,sizeof(int));g->last=calloc(N,sizeof(int));g->mark=calloc(M,sizeof(int));
    g->log=calloc(1+maxlog,sizeof(rec));g->stack=calloc(1+N,sizeof(choice));
    g->adj=calloc(N+1,sizeof(int));g->next=calloc(2*ne,sizeof(neighbor));
    g->in=calloc(N,sizeof(int));g->q=calloc(N,sizeof(int));
    if(!(g->C&&g->last&&g->mark&&g->log&&g->stack&&g->adj&&g->next&&g->in&&g->q))return -5;
    for(int i=0;i<N;i++){g->C[i]=C0[i];g->rem+=C0[i]-1;}
    g->initial=g->rem;
    for(int j=0;j<ne;j++){g->adj[E[j].x+1]++;g->adj[E[j].y+1]++;}
    for(int i=1;i<=N;i++)g->adj[i]+=g->adj[i-1];
    for(int j=0;j<ne;j++){
        int x=E[j].x,y=E[j].y;
        g->next[g->adj[x]+g->in[x]++]=(neighbor){y,E[j].d};
        g->next[g->adj[y]+g->in[y]++]=(neighbor){x,E[j].d};
    }
    memset(g->in,0,N*sizeof(int));
    int f=-1,scan=0,high=0,first=-1,nf=0,total=0;
    while(!g->stops){
        if((total++%16)==0 && (double)clock()/CLOCKS_PER_SEC>g->deadline){g->stops=2;break;}
        if(f>=0){
            ++nf;
            int dep=g->log[g->last[f]].dep;
            if(first<0)first=scan;
            if(!dep||nf>budget){g->stops=3;break;}
            choice ch=g->stack[dep];g->depth=dep-1;
            undo(g,ch.head);scan=ch.scan;
            int x=ch.u,*a=g->D+g->start[x],n=g->C[x];
            int i=0;while(i<n && a[i]!=ch.chosen)i++;
            if(i==n){g->stops=4;break;}
            a[i]=a[n-1];a[n-1]=ch.chosen;
            change(g,x,n-1,g->depth);
            f=spread(g);
            continue;
        }
        while(scan<N && g->C[order[scan]]==1)++scan;
        if(scan>high)high=scan;
        if(scan==N)break;
        int x=order[scan],*a=D+start[x];
        int index=pick(g,x),val=a[index];
        a[index]=a[0];a[0]=val;
        g->stack[++g->depth]=(choice){x,g->tt,val,scan};
        if(g->depth>g->maxdepth)g->maxdepth=g->depth;
        change(g,x,1,g->depth);
        f=spread(g);
    }
    stats[0]=first;stats[1]=high;stats[2]=g->maxdepth;stats[3]=g->depth;stats[4]=nf;
    stats[5]=g->rem;stats[6]=g->initial;stats[7]=g->tt;stats[8]=scan;stats[9]=(int)(g->visits/1000);
    for(int i=0;i<N;i++)out[i]=g->C[i]==1?D[start[i]]:-1;
    free(g->C);free(g->last);free(g->mark);free(g->log);free(g->stack);free(g->adj);free(g->next);free(g->in);free(g->q);
    return g->stops;
}
