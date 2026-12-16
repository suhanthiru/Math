/* Search only. A positive table is verified independently after extraction.
   Masks for all pin balls are shared. Large word domains are implicit. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
#include <time.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t W;
typedef struct {int a,b,d;} Edge;
typedef struct {int x,e,d;} Neighbor;
typedef struct {W lo,hi;} Code;
typedef struct {
   int n,m,K,stride,u;
   int *C,*D,*offset,*yoff,*ystep,*idx,*rev,*queue,*tq,*used,*stamp,*possible;
   int *trace,*stats;
   int head,tail,gen,mark,limit,cap,fail,guesses,nt,tmax;
   W *A,*tmp;
   Neighbor *nb;
   Code *Y,*X,*labels;
   unsigned seed;
} Box;
static inline Code compact(unsigned char *x){
    Code v={0};memcpy(&v.lo,x,8);v.hi=x[8];return v;
}
static inline int can(Box*g,int x,int y){
   Code a=g->X[x],b=g->Y[y];
   W mask=UINT64_C(0x8080808080808080);
   return ((((a.lo|mask)-b.lo)&mask)==mask) && (a.hi>=b.hi);
}
static inline int dist(Box*g,int x,int y){
   Code a=g->labels[x],b=g->labels[y];
   return __builtin_popcountll(a.lo^b.lo)+__builtin_popcountll(a.hi^b.hi);
}
static inline unsigned random32(Box*g){
    unsigned x=g->seed;x^=x<<13;x^=x>>17;x^=x<<5;
    return g->seed=x;
}
static inline int *domain(Box*g,int x){
   return g->D+(size_t)x*g->K;
}
static inline void push(Box*g,int x){
   if(!g->used[x]){g->used[x]=1;g->queue[g->tail++%g->n]=x;}
}
static int pins(Box*g,int x,int *tmp,int storemax){
    int u=g->u,s=g->stride,m=0;
    W *r[9],*b=g->tmp;Code c=g->X[x];unsigned char*p=(unsigned char*)&c;
    for(int j=0;j<9;j++)r[j]=g->A+((size_t)s*j+p[j])*u;
    for(int j=0;j<u;j++){
        W a=r[8][j]&r[0][j]&r[1][j]&r[2][j];
        if(a)a&=r[3][j]&r[4][j]&r[5][j]&r[6][j]&r[7][j];
        b[j]=a;m+=__builtin_popcountll(a);
    }
    if(m<=storemax){
        int k=0;
        for(int j=0;j<u;j++){
            W z=b[j];
            while(z){tmp[k++]=64*j+__builtin_ctzll(z);z&=z-1;}
        }
    }
    return m;
}
API int pin_counts(int n,int m,int K,int stride,W*A,unsigned char*dx,int*C,int*D){
    Box b={0};Box*g=&b;
    g->n=n;g->m=m;g->u=(m+63)/64;g->stride=stride;g->A=A;g->K=K;g->D=D;
    Code c={0};g->tmp=malloc(g->u*sizeof(W));
    if(!g->tmp)return -1;
    for(int i=0;i<n;i++){
        c=compact(dx+9*i);g->X=&c;
        C[i]=pins(g,0,domain(g,i),K);
        if(C[i]<=0){free(g->tmp);return i+1;}
    }
    free(g->tmp);return 0;
}
static int setup(Box*g,int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep){
    g->n=n;g->m=m;g->u=(m+63)/64;g->K=K;g->stride=stride;g->A=A;
    g->C=C;g->D=D;g->labels=labels;g->yoff=yoff;g->ystep=ystep;g->idx=idx;g->rev=rev;
    g->tmp=malloc(g->u*sizeof(W));
    g->X=malloc(n*sizeof(Code));g->Y=malloc(m*sizeof(Code));
    g->offset=calloc(n+1,sizeof(int));g->nb=malloc(2*(size_t)ne*sizeof(Neighbor));
    g->used=calloc(n,sizeof(int));g->queue=malloc(n*sizeof(int));
    g->tq=malloc(nall*sizeof(int));g->stamp=calloc(nall,sizeof(int));g->possible=malloc(m*sizeof(int));
    if(!g->X||!g->Y||!g->nb||!g->queue||!g->used||!g->offset||!g->tq||!g->stamp||!g->tmp||!g->possible)return -1;
    for(int i=0;i<n;i++)g->X[i]=compact(dx+9*i);
    for(int i=0;i<m;i++)g->Y[i]=compact(dy+9*i);
    for(int i=0;i<ne;i++){g->offset[e[i].a+1]++;g->offset[e[i].b+1]++;}
    for(int i=1;i<=n;i++)g->offset[i]+=g->offset[i-1];
    for(int i=0;i<ne;i++){
       int a=e[i].a,b=e[i].b,d=e[i].d;
       g->nb[g->offset[a]+g->used[a]++]=(Neighbor){b,i,d};
       g->nb[g->offset[b]+g->used[b]++]=(Neighbor){a,i,d};
    }
    memset(g->used,0,n*sizeof(int));
    return 0;
}
static void release(Box*g){
    free(g->tmp);free(g->X);free(g->Y);free(g->nb);free(g->offset);free(g->used);free(g->queue);
    free(g->tq);free(g->stamp);free(g->possible);
}
/* All step-one output counts, including odd intermediate vertices, form a
   shortest path subgraph of the output box. Thus this small BFS gives exact
   even-label balls. */
static int ball(Box*g,int*t,int c,int d){
    int z=++g->gen;int end=c,start=0;
    for(int i=0;i<c;i++){
        int a=g->idx[t[i]];
        g->stamp[a]=z;g->tq[i]=a;
    }
    for(int r=0;r<d;r++){
        int stop=end;
        for(int j=start;j<stop;j++){
            int a=g->tq[j];
            for(int h=g->yoff[a];h<g->yoff[a+1];h++){
                int b=g->ystep[h];
                if(g->stamp[b]!=z){g->stamp[b]=z;g->tq[end++]=b;}
            }
        }
        start=stop;
    }
    int k=0;
    for(int j=0;j<end;j++){
        int a=g->rev[g->tq[j]];
        if(a>=0)g->possible[k++]=a;
    }
    return k;
}
static void note(Box*g,int x,int y){
    if(!g->trace||g->nt>=g->tmax)return;
    g->trace[2*g->nt]=x;g->trace[2*g->nt+1]=y;g->nt++;
}
static int spread(Box*g,int tolerate){
    int K=g->K;
    while(g->head<g->tail){
        int x=g->queue[g->head++%g->n];g->used[x]=0;
        if(g->head%75000==0) {
            fprintf(stderr,"frontier %d of %d guesses %d deferred %d time %.1f\n",g->head,g->tail,g->guesses,g->fail,(double)clock()/CLOCKS_PER_SEC);
            fflush(stderr);
        }
        int c=g->C[x];if(c<=0)continue;
        if(c>K)return -3;
        int *src=domain(g,x);
        int at=g->offset[x],end=g->offset[x+1];
        int steps=0;
        for(int h=at;h<end;h++)if(g->C[g->nb[h].x])steps|=1<<g->nb[h].d;
        while(steps){
            int d=__builtin_ctz(steps);steps&=steps-1;
            int len=-1;
            for(int h=at;h<end;h++){
                Neighbor nb=g->nb[h];if(nb.d!=d)continue;
                int y=nb.x,a=g->C[y],k=0;if(!a)continue;
                int *dst=domain(g,y);
                if(a>K && d>=6 && c>1)continue;
                if(a<=K && (len<0&&(d>=4||a*c<=140))){
                    for(int j=0;j<a;j++){
                       int q=dst[j];
                       for(int z=0;z<c;z++)if(dist(g,src[z],q)<=d){dst[k++]=q;break;}
                    }
                }else if(a>K && d>=4){
                    // Filtering the pin intersection is much cheaper than a
                    // multi-source ball of large radius. Stop at capacity.
                    int count=pins(g,y,g->possible,g->m);
                    for(int j=0;j<count;j++){
                        int q=g->possible[j];
                        int w=0;
                        while(w<c && dist(g,src[w],q)>d)w++;
                        if(w<c){
                            if(k==K){k++;break;}
                            dst[k++]=q;
                        }
                    }
                    if(k>K)continue;
                }else{
                    if(len<0)len=ball(g,src,c,d);
                    if(a<=K){
                         for(int j=0;j<a;j++){
                            int q=dst[j];
                            if(g->stamp[g->idx[q]]==g->gen)dst[k++]=q;
                         }
                    }else{
                         for(int z=0;z<len;z++){
                            int q=g->possible[z];
                            if(can(g,y,q)){
                                if(k==K){k=K+1;break;}
                                dst[k++]=q;
                            }
                         }
                         if(k>K)continue;
                    }
                }
                if(k==a)continue;
                note(g,y,x);
                if(a>K && k>0){
                    // Account for earlier previously implicit constraints.
                    for(int j=g->offset[y];j<g->offset[y+1] && k>0;j++){
                        Neighbor o=g->nb[j];int q=o.x,m=g->C[q];
                        if(q==x||!m||m>g->cap)continue;
                        int *list=domain(g,q),z=0;
                        for(int r=0;r<k;r++){
                            int t=0;
                            while(t<m && dist(g,list[t],dst[r])>o.d)t++;
                            if(t<m)dst[z++]=dst[r];
                        }
                        if(z<k)note(g,y,q);
                        k=z;
                    }
                }
                g->C[y]=k;
                if(!k){
                    if(!tolerate)return y+1;
                    g->fail++;
                }else if(k<=g->cap)push(g,y);
            }
        }
    }
    return 0;
}
static int choice(Box*g,int x,int mode){
    int a=g->C[x],*D=domain(g,x);
    if(a>g->K){D=g->possible;a=pins(g,x,D,g->m);}
    int best=-1;
    double score0=-1e99;
    int n=g->offset[x+1]-g->offset[x];
    for(int j=0;j<a;j++){
        int z=D[j],ok=1;
        double score=(random32(g)/4294967296.)*((mode&2)?0.5:0.0001);
        for(int i=0;i<n;i++){
            Neighbor nb=g->nb[g->offset[x]+i];int y=nb.x,b=g->C[y];
            if(!b||b>g->K)continue;
            int k=0,*r=domain(g,y);
            for(int h=0;h<b;h++)k+=(dist(g,z,r[h])<=nb.d);
            if(!k){ok=0;break;}
            score+=(mode&1)?log((double)k):(double)k/b;
        }
        if(ok&&score>score0){best=z;score0=score;}
    }
    return best;
}
API int force(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*order,int cap,int mode,int seed,int *Z,int *trace,int limit,int*stats){
    Box b={0};Box*g=&b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->seed=seed+1999;g->cap=cap;g->tmax=limit;g->trace=trace;
    for(int j=0;j<n;j++)if(C[order[j]]>0&&C[order[j]]<=(mode<0?cap:1))push(g,order[j]);
    rc=spread(g,mode>=0);
    if(mode>=0){
        for(int j=0;j<n&&!rc;j++){
            int x=order[j];if(C[x]<=1)continue;
            int z=choice(g,x,mode);
            if(z<0){C[x]=0;g->fail++;continue;}
            C[x]=1;domain(g,x)[0]=z;push(g,x);g->guesses++;
            rc=spread(g,1);
        }
        for(int j=0;j<n;j++)Z[j]=C[j]?domain(g,j)[0]:-1;
    }
    stats[0]=g->fail;stats[1]=g->guesses;stats[2]=g->nt;stats[3]=g->head;
    release(g);return rc;
}
