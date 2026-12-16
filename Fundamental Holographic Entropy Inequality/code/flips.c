/* Solve a two-output-coordinate subproblem by moving whole components.
   If two words agree at both bits, flipping just one of them costs two.
   Thus tight agreeing edges carry the flip. All other edges are harmless. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#define API __declspec(dllexport)
typedef uint64_t W;
typedef struct {W lo,hi;} Code;
typedef struct {int a,b,d;} Edge;
typedef struct {int x,e;} Arc;
typedef struct {
    int n,m,r,bits,*index,*todo,*mark,generation,*bad,numbad,*pos;
    unsigned char *dx;
    int8_t *slack;
    Code *v,*pin;
    Edge *E;
    Arc *arcs;
    unsigned seed;
    int changes,total,probes,limit;
} Network;
static inline unsigned rnd(Network*p){
    unsigned x=p->seed;x^=x<<13;x^=x>>17;x^=x<<5;
    return p->seed=x;
}
static inline Code diff(Code x,Code y){return (Code){x.lo^y.lo,x.hi^y.hi};}
static inline int dist(Code x,Code y){
    return __builtin_popcountll(x.lo^y.lo)+__builtin_popcountll(x.hi^y.hi);
}
static inline int agrees(Code a,Code b,Code mask){
    return !(((a.lo^b.lo)&mask.lo)|((a.hi^b.hi)&mask.hi));
}
static inline Code bit(int i){
    if(i<64)return (Code){1ULL<<i,0};
    else return (Code){0,1ULL<<(i-64)};
}
static inline void update(Network*p,int i){
    Edge e=p->E[i];
    int s=e.d-dist(p->v[e.a],p->v[e.b]);
    p->slack[i]=s;int j=p->pos[i];
    if(s<0&&!j){p->bad[p->numbad++]=i;p->pos[i]=p->numbad;}
    if(s>=0&&j){
        int q=p->bad[--p->numbad];p->bad[j-1]=q;
        p->pos[q]=j;p->pos[i]=0;
    }
}
static int probe(Network*p,int root,Code mask,int bound){
    int a=0,z=1,t=++p->generation;p->probes++;
    p->todo[0]=root;p->mark[root]=t;
    Code target=p->v[root];
    while(a<z){
        int x=p->todo[a++];
        for(int j=0;j<p->r;j++){
           if(agrees(target,p->pin[j],mask) &&
              dist(p->v[x],p->pin[j])+2>p->dx[x*p->r+j])return -1;
        }
        for(int i=p->index[x];i<p->index[x+1];i++){
            Arc e=p->arcs[i];
            if(p->slack[e.e]>=2||p->mark[e.x]==t||!agrees(target,p->v[e.x],mask))continue;
            if(z>=bound)return -2;
            p->todo[z++]=e.x;p->mark[e.x]=t;
        }
    }
    return z;
}
static void flip(Network*p,Code mask,int size){
    p->changes++;p->total+=size;
    for(int i=0;i<size;i++){
        int x=p->todo[i];
        p->v[x]=diff(p->v[x],mask);
    }
    for(int i=0;i<size;i++){
        int x=p->todo[i];
        for(int j=p->index[x];j<p->index[x+1];j++){
            Arc e=p->arcs[j];
            if(p->mark[e.x]!=p->generation)update(p,e.e);
        }
    }
}
static int improve(Network*p,int j,int limit){
    Edge e=p->E[j];int bits[128],n=0;
    Code d=diff(p->v[e.a],p->v[e.b]);
    while(d.lo){bits[n++]=__builtin_ctzll(d.lo);d.lo&=d.lo-1;}
    while(d.hi){bits[n++]=__builtin_ctzll(d.hi)+64;d.hi&=d.hi-1;}
    for(int i=1;i<n;i++){int a=rnd(p)%(i+1),v=bits[i];bits[i]=bits[a];bits[a]=v;}
    for(int i=1;i<n;i++)for(int k=0;k<i;k++){
        Code mask=diff(bit(bits[i]),bit(bits[k]));
        int swap=rnd(p)&1;
        for(int u=0;u<=1;u++){
           int root=(swap^u)?e.a:e.b;
           int z=probe(p,root,mask,limit);
           if(z>0){flip(p,mask,z);return 1;}
        }
    }
    return 0;
}
API int components(int n,int m,Edge*E,int r,Code*pin,unsigned char*dx,Code*v,
                   int bits,int seed,int bound,int rounds,int seconds,int*stats){
    Network g={0};Network*p=&g;int rc=-1;
    p->n=n;p->m=m;p->E=E;p->r=r;p->pin=pin;p->dx=dx;p->v=v;p->seed=seed+17;p->bits=bits;
    p->index=calloc(n+1,sizeof(int));p->todo=malloc(n*sizeof(int));p->mark=calloc(n,sizeof(int));
    p->bad=malloc(m*sizeof(int));p->pos=calloc(m,sizeof(int));p->arcs=malloc(2*(size_t)m*sizeof(Arc));
    p->slack=malloc(m);
    if(!p->index||!p->todo||!p->mark||!p->bad||!p->pos||!p->arcs||!p->slack)goto done;
    for(int j=0;j<m;j++){
        p->index[E[j].a+1]++;p->index[E[j].b+1]++;update(p,j);
    }
    for(int i=1;i<=n;i++)p->index[i]+=p->index[i-1];
    for(int j=0;j<m;j++){
        Edge e=E[j];
        p->arcs[p->index[e.a]+p->mark[e.a]++]=(Arc){e.b,j};
        p->arcs[p->index[e.b]+p->mark[e.b]++]=(Arc){e.a,j};
    }
    memset(p->mark,0,n*sizeof(int));
    stats[0]=p->numbad;
    double stop=clock()/(double)CLOCKS_PER_SEC+seconds;
    int last=0;
    for(int it=0;it<rounds&&p->numbad;it++){
        int count=p->numbad,sz=it==0?32:(it==1?2048:bound);
        int *list=malloc(count*sizeof(int));memcpy(list,p->bad,count*sizeof(int));
        for(int i=0;i<count;i++){
            int k=i+rnd(p)%(count-i),j=list[k];list[k]=list[i];
            if(p->slack[j]<0)improve(p,j,sz);
            if(clock()/(double)CLOCKS_PER_SEC>stop)break;
        }
        free(list);
        int now=p->numbad;
        fprintf(stderr,"flip round %d bad %d changed %d size %d trials %d time %.1f\n",it,now,p->changes,p->total,p->probes,clock()/(double)CLOCKS_PER_SEC);
        fflush(stderr);
        if(clock()/(double)CLOCKS_PER_SEC>stop||!now)break;
        if(now!=count)last=it;
        if(it>=2 && it-last>=2)break;
    }
    rc=p->numbad;stats[1]=p->changes;stats[2]=p->total;stats[3]=p->probes;
done:
    free(p->index);free(p->todo);free(p->mark);free(p->bad);free(p->pos);free(p->arcs);free(p->slack);
    return rc;
}
