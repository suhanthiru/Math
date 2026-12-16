/* Pin-preserving complementary output flips along a connected region.
   Search only. An independent full verifier must check any proposed map. */
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#include <string.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t mask;
typedef struct {int a,b,d;} Edge;
typedef struct {int y,d;} Step;
typedef struct {
    int N,M,it,turn,seed;
    Edge *E;mask *Y;
    int *frozen,*off,*q,*used;
    Step *near;
} Graph;
static unsigned rand32(Graph*g){
    unsigned x=(unsigned)g->seed;
    x^=x<<13;x^=x>>17;x^=x<<5;return (unsigned)(g->seed=x);
}
static int tryflip(Graph*g,int x,mask F,int cap,int apply){
    if(g->frozen[x])return -1;
    int tag=++g->it;
    int a=0,b=1;
    g->q[0]=x;g->used[x]=tag;
    while(a<b){
        int u=g->q[a++];
        mask y=g->Y[u];
        for(int j=g->off[u];j<g->off[u+1];j++){
            Step e=g->near[j];
            int v=e.y;
            if(g->used[v]==tag)continue;
            mask d=y^g->Y[v];
            if((d&F) || __builtin_popcountll(d)<e.d)continue;
            if(g->frozen[v])return -1;
            g->used[v]=tag;
            g->q[b++]=v;
            if(b>cap)return -2;
        }
    }
    if(apply)for(int i=0;i<b;i++)g->Y[g->q[i]]^=F;
    return b;
}
static int repair(Graph*g,Edge e,int cap,int mode,int*stats){
    mask d=g->Y[e.a]^g->Y[e.b];
    if(__builtin_popcountll(d)<=e.d)return 0;
    int u=-1,best=cap+1,tot=0;
    mask f=0;
    while(d){
        mask a=d&-d;d-=a;
        for(mask m=d;m;m&=m-1){
            mask t=a|(m&-m);
            for(int h=0;h<2;h++){
                int x=h?e.a:e.b;
                int n=tryflip(g,x,t,best-1,0);
                if(n==-1){stats[4]++;continue;}
                if(n==-2){stats[5]++;continue;}
                if(mode==1){if(rand32(g)%++tot==0){u=x;f=t;}}
                else if(n<best){best=n;u=x;f=t;}
            }
        }
    }
    if(u<0)return -1;
    return tryflip(g,u,f,cap,1);
}
API int pairswap(int N,int M,Edge*E,mask*Y,int*fixed,int seed,int cap,int mode,int seconds,int*stats){
    Graph G={0},*g=&G;
    g->N=N;g->M=M;g->E=E;g->Y=Y;g->frozen=fixed;g->seed=149+seed;
    g->off=calloc(N+1,sizeof(int));g->near=malloc(2*M*sizeof(Step));
    g->q=malloc(N*sizeof(int));g->used=calloc(N,sizeof(int));
    int *bad=malloc(M*sizeof(int));
    if(!g->off||!g->near||!g->q||!g->used||!bad)return -2;
    for(int j=0;j<M;j++){g->off[E[j].a+1]++;g->off[E[j].b+1]++;}
    for(int i=0;i<N;i++)g->off[i+1]+=g->off[i];
    memcpy(g->q,g->off,N*sizeof(int));
    for(int j=0;j<M;j++){
        Edge e=E[j];
        g->near[g->q[e.a]++]=(Step){e.b,e.d};
        g->near[g->q[e.b]++]=(Step){e.a,e.d};
    }
    int m=0;
    for(int j=0;j<M;j++)if(__builtin_popcountll(Y[E[j].a]^Y[E[j].b])>E[j].d)bad[m++]=j;
    stats[0]=m;int go=1;
    double end=clock()/(double)CLOCKS_PER_SEC+seconds;
    while(m && go){
        go=0;
        for(int j=m-1;j>0;j--){int k=rand32(g)%(j+1),t=bad[k];bad[k]=bad[j];bad[j]=t;}
        for(int i=0;i<m;i++){
            int z=repair(g,E[bad[i]],cap,mode,stats);
            if(z>0){go=1;stats[1]++;stats[2]+=z;if(z>stats[3])stats[3]=z;}
            if(clock()/(double)CLOCKS_PER_SEC>end){go=0;break;}
        }
        int c=0;
        for(int k=0;k<m;++k){
            Edge e=E[bad[k]];if(__builtin_popcountll(Y[e.a]^Y[e.b])>e.d)bad[c++]=bad[k];
        }
        m=c;
    }
    free(g->off);free(g->near);free(g->q);free(g->used);free(bad);
    return m;
}
