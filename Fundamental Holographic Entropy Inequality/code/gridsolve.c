/* Mixed-grid and product-domain search. General finite graph version.
   The certificates are checked separately with integer arithmetic. */
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <math.h>
#ifdef _WIN32
# define EXPORT __declspec(dllexport)
#else
# define EXPORT
#endif
typedef uint64_t word;
typedef struct {int a,b,d;} edge;
typedef struct {int y,j,d;} nb;
typedef struct {
    int n,m,w,ne,nw;
    int *offset;
    const edge *E;
    nb *N;
    word *D,*B,*P;
    int *C,*Z,*in,*queue,*starts,*list;
    int st,en,fails,guesses,seq,cap;
    unsigned int seed;
    int *active,*where,*age;
    unsigned short *wt;
    int bad;
} ctx;
static inline unsigned int rand32(ctx*g){
    unsigned x=g->seed;
    x^=x<<13;x^=x>>17;x^=x<<5;
    g->seed=x;
    return x;
}
static inline word *dom(ctx*g,int x){return g->D+(size_t)x*g->w;}
static inline word *ball(ctx*g,int z,int d){return g->B+((size_t)d*g->m+z)*g->w;}
static int init(ctx*g){
    int n=g->n;
    g->offset=calloc(n+1,sizeof(int));
    g->N=malloc((size_t)g->ne*2*sizeof(nb));
    int *cur=calloc(n,sizeof(int));
    if(!cur||!g->N||!g->offset)return -1;
    for(int i=0;i<g->ne;i++){
        edge e=g->E[i];if(e.a>=n||e.b>=n||e.a<0||e.b<0||e.d<1||(e.d>15&&!g->list))return -2;
        g->offset[e.a+1]++;g->offset[e.b+1]++;
    }
    for(int i=1;i<=n;i++){
        if(g->offset[i]>192)return -3;
        g->offset[i]+=g->offset[i-1];
    }
    memcpy(cur,g->offset,n*sizeof(int));
    for(int i=0;i<g->ne;i++){
        edge e=g->E[i];
        g->N[cur[e.a]++]=(nb){e.b,i,e.d};
        g->N[cur[e.b]++]=(nb){e.a,i,e.d};
    }
    free(cur);return 0;
}
static inline int first(word*r,int w){
    for(int j=0;j<w;j++)if(r[j])return 64*j+__builtin_ctzll(r[j]);
    return -1;
}
static void enqueue(ctx*g,int x){
    if(!g->in[x]){g->in[x]=1;g->queue[g->en++%g->n]=x;}
}
static int spread(ctx*g,int tolerate){
    int w=g->w;
    word buf[16][1024],next[1024];
    while(g->st<g->en){
        int x=g->queue[g->st++%g->n];
        g->in[x]=0;
        if(!g->C[x])continue;
        word*p=dom(g,x);
        int z=first(p,w);if(z<0)return -10;
        int ready[16]={0};
        for(int i=g->offset[x];i<g->offset[x+1];i++){
            nb h=g->N[i];
            int y=h.y,d=h.d;
            if(!g->C[y]||(g->C[x]>1&&g->C[y]==1))continue;
            word *q=dom(g,y),*b;
            if(g->C[x]==1)b=ball(g,z,d);
            else{
                b=buf[d];
                if(!ready[d]){
                    ready[d]=1;
                    memcpy(b,ball(g,z,d),w*sizeof(word));
                    for(int j=z/64;j<w;j++){
                        word r=p[j];if(j==z/64)r&=r-1;
                        while(r){
                            int k=64*j+__builtin_ctzll(r);r&=r-1;
                            word *v=ball(g,k,d);
                            for(int t=0;t<w;t++)b[t]|=v[t];
                        }
                    }
                }
            }
            int c=0;
            for(int j=0;j<w;j++){next[j]=q[j]&b[j];c+=__builtin_popcountll(next[j]);}
            if(c==g->C[y])continue;
            g->C[y]=c;
            if(!c){
                if(!tolerate)return y+1;
                g->fails++;
                continue;
            }
            memcpy(q,next,w*sizeof(word));
            if(c<=g->cap)enqueue(g,y);
        }
    }
    return 0;
}
static int pick(ctx*g,int x,int mode){
    word *r=dom(g,x);
    int best=-1;
    double score0=-1e100;
    for(int j=0;j<g->w;j++){
        word t=r[j];
        while(t){
            int z=64*j+__builtin_ctzll(t);t&=t-1;
            int ok=1;double score=rand32(g)/4294967296.*((mode&2)?.35:.00001);
            for(int i=g->offset[x];i<g->offset[x+1];i++){
                nb h=g->N[i];int y=h.y;
                if(g->C[y]<=1)continue;
                word *b=ball(g,z,h.d),*q=dom(g,y);
                int count=0;
                for(int k=0;k<g->w;k++)count+=__builtin_popcountll(b[k]&q[k]);
                if(!count){ok=0;break;}
                score+=(mode&1)?log((double)count):((double)count)/g->C[y];
            }
            if(ok&&score>score0){best=z;score0=score;}
        }
    }
    return best;
}
EXPORT int initial(int n,int m,int ne,edge *E,int *C,word *D,word *B,int *order,int *Z,
                   int seed,int cap,int mode,int *stats){
    ctx box={0},*g=&box;
    g->n=n;g->m=m;g->ne=ne;g->E=E;g->C=C;g->D=D;g->B=B;g->w=(m+63)/64;
    g->Z=Z;g->seed=seed+911;g->cap=cap;
    if(g->w>1024)return -9;
    int rc=init(g);if(rc)return rc;
    g->in=calloc(n,sizeof(int));g->queue=malloc(n*sizeof(int));
    if(!g->in||!g->queue)return -6;
    if(mode<0){
        for(int i=0;i<n;i++)if(C[order[i]]<=cap)enqueue(g,order[i]);
        rc=spread(g,0);
    }else{
        for(int i=0;i<n;i++)if(C[i]==1)enqueue(g,i);
        rc=spread(g,1);
        for(int j=0;j<n&&!rc;j++){
            int x=order[j];
            if(C[x]<=1)continue;
            int z=pick(g,x,mode);
            if(z<0){C[x]=0;g->fails++;continue;}
            word *p=dom(g,x);
            memset(p,0,g->w*sizeof(word));p[z/64]=1ULL<<(z%64);
            C[x]=1;enqueue(g,x);g->guesses++;
            rc=spread(g,1);
        }
        for(int i=0;i<n;i++)Z[i]=C[i]?first(dom(g,i),g->w):-1;
    }
    stats[0]=g->fails;stats[1]=g->guesses;stats[2]=g->en;
    free(g->queue);free(g->in);free(g->N);free(g->offset);
    return rc;
}
static inline int dist(ctx*g,int u,int v){
    word*a=g->P+g->nw*u,*b=g->P+g->nw*v;
    int s=__builtin_popcountll(a[0]^b[0]);
    for(int i=1;i<g->nw;i++)s+=__builtin_popcountll(a[i]^b[i]);
    return s;
}
static void update(ctx*g,int x,int z){
    g->Z[x]=z;
    for(int i=g->offset[x];i<g->offset[x+1];i++){
        nb h=g->N[i];int w=g->Z[h.y];if(w<0)continue;
        int j=h.j,p=g->where[j];
        if(dist(g,z,w)>h.d){
            if(!p){g->active[g->bad]=j;g->where[j]=++g->bad;}
        }else if(p){
            int back=g->active[--g->bad];
            g->active[p-1]=back;g->where[back]=p;
            g->where[j]=0;
        }
    }
}
static inline void search(ctx*g,int x,int target,int d,int step,int mode,int *best,int *who,int *val,int *ties){
    if(g->C[x]<2&&g->Z[x]>=0)return;
    int pen[192],limit[192],p[192],all=0,m=0;
    for(int i=g->offset[x];i<g->offset[x+1];i++){
        nb h=g->N[i];int z=g->Z[h.y];if(z<0)continue;
        pen[m]=1+g->wt[h.j];limit[m]=h.d;p[m]=z;
        if(g->where[h.j])all+=pen[m];
        m++;
    }
    int tabu=(step>4&&step-g->age[x]<4)?2:0;
    word*R=g->list?NULL:dom(g,x);
    word*mask=(!g->list&&(mode&1)&&target>=0)?ball(g,target,d):NULL;
    int upper=g->list?g->C[x]:g->w;
    for(int j=0;j<upper;j++){
        word t=g->list?1:(mask?R[j]&mask[j]:R[j]);
        while(t){
            int z=g->list?g->list[g->starts[x]+j]:64*j+__builtin_ctzll(t);t&=t-1;
            if(g->list&&(mode&1)&&target>=0&&dist(g,z,target)>d)continue;
            if(z==g->Z[x])continue;
            int cost=tabu-all;
            for(int i=0;i<m;i++){
                int excess=dist(g,z,p[i])-limit[i];
                if(excess>0)cost+=pen[i]*((mode&2)?(excess+1)/2:1);
                if(cost>*best)break;
            }
            if(cost<=*best){
                if(cost<*best)*ties=0;
                if(rand32(g)%(++*ties)==0){*who=x;*val=z;}
                *best=cost;
            }
        }
    }
}
static int do_improve(int n,int m,int ne,edge*E,int *C,word *D,word *B,int nw,word *P,
                 int *input,int *result,int seed,int mode,int maxsteps,int seconds,int*stats,int *starts,int *list){
    ctx box={0},*g=&box;
    g->n=n;g->m=m;g->ne=ne;g->E=E;g->C=C;g->D=D;g->B=B;g->w=(m+63)/64;
    g->P=P;g->nw=nw;g->seed=seed+33;g->starts=starts;g->list=list;
    int rc=init(g);if(rc)return rc;
    g->Z=malloc(n*sizeof(int));g->age=calloc(n,sizeof(int));
    g->active=malloc(ne*sizeof(int));g->where=calloc(ne,sizeof(int));g->wt=calloc(ne,sizeof(unsigned short));
    if(!g->Z||!g->age||!g->where||!g->wt||!g->active)return -6;
    memcpy(g->Z,input,n*sizeof(int));
    for(int x=0;x<n;x++)if(input[x]>=0)update(g,x,input[x]);
    stats[0]=g->bad;
    for(int x=0;x<n;x++)if(input[x]<0){
        int b=1000000,y=-1,z=-1,u=0;
        search(g,x,-1,0,0,mode,&b,&y,&z,&u);if(z<0)return -7;
        update(g,x,z);
    }
    int best=g->bad,prev=0;
    stats[1]=best;
    memcpy(result,g->Z,n*sizeof(int));
    double stop=clock()/(double)CLOCKS_PER_SEC+seconds;
    int step=0;
    for(step=1;g->bad&&step<=maxsteps;step++){
        if(step%2048==0&&clock()/(double)CLOCKS_PER_SEC>=stop)break;
        int e=g->active[rand32(g)%g->bad];
        edge h=E[e];
        int b=99999999,y=-1,z=-1,u=0,local=mode;
        if(rand32(g)%100<8)local^=1;
        search(g,h.a,g->Z[h.b],h.d,step,local,&b,&y,&z,&u);
        search(g,h.b,g->Z[h.a],h.d,step,local,&b,&y,&z,&u);
        if(y<0)continue;
        if(b>=0){
            if(g->wt[e]<512)g->wt[e]++;
            if(b>0 && (rand32(g)&7)!=0)continue;
        }
        update(g,y,z);
        g->age[y]=step;
        if(g->bad<best){
            best=g->bad;prev=step;
            memcpy(result,g->Z,n*sizeof(int));
        }
        if(g->bad>best*4+40||step-prev>3000000)break;
    }
    stats[2]=best;stats[3]=step;stats[4]=prev;stats[5]=g->bad;
    free(g->age);free(g->where);free(g->active);free(g->wt);free(g->Z);free(g->offset);free(g->N);
    return best;
}
EXPORT int improve(int n,int m,int ne,edge*E,int *C,word *D,word *B,int nw,word *P,
                 int *input,int *result,int seed,int mode,int maxsteps,int seconds,int*stats){
    return do_improve(n,m,ne,E,C,D,B,nw,P,input,result,seed,mode,maxsteps,seconds,stats,NULL,NULL);
}
