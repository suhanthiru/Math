/* Heuristic bitset search on merged input cubes. All results checked separately. */
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#include <stdio.h>
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef uint64_t word;
typedef struct { int x,dep,sz; long long offset; } change;
typedef struct { int x,z,scan; long long head; } branch;
typedef struct {
    int n,m,w,r,lim,cap;
    int *q,*in,*count,*wt,*order;
    int begin, end, nfix, steps, nbad;
    unsigned int state;
    word *domains, *balls;
    int *dep,depth,logging,errors;
    long long head,offset,maxhead,maxoffset;
    change *hist;
    word *bits;
    branch *stack;
} sys;
#define LOGSIZE 2000000
#define MASKSIZE 20000000
static inline word* row(sys *g,int x){return g->domains+(size_t)g->w*x;}
static inline word* ball(sys *g,int z,int d){return g->balls+((size_t)d*g->m+z)*g->w;}
static inline unsigned int rnd(sys*g){
    unsigned int x=g->state;
    x^=x<<13;x^=x>>17;x^=x<<5;
    return g->state=x;
}
static void enqueue(sys*g,int x){
    if(g->in[x])return;
    g->in[x]=1;
    g->q[g->end++ % g->n]=x;
}
static inline int first(word *p,int w){
    for(int j=0;j<w;++j)if(p[j])return 64*j+__builtin_ctzll(p[j]);
    return -1;
}
static void replace(sys*g,int x,int dep,word*keep,int newcount){
    word *p=row(g,x);
    if(g->logging){
        g->hist[g->head++ % LOGSIZE]=(change){x,g->dep[x],g->count[x],g->offset};
        /* Save the old nonzero blocks. */
        int cnt=0;
        for(int j=0;j<g->w;j++)if(p[j] && p[j]!=keep[j]){
            g->bits[g->offset++%MASKSIZE]=j;
            g->bits[g->offset++%MASKSIZE]=p[j];
            cnt++;
        }
        (void)cnt;
    }
    if(g->count[x]==1)g->nfix--;
    if(newcount==1)g->nfix++;
    g->dep[x]=dep;
    g->count[x]=newcount;
    memcpy(p,keep,sizeof(word)*g->w);
}
static int rewind_to(sys*g,long long head){
    for(int j=g->begin;j<g->end;j++)g->in[g->q[j%g->n]]=0;
    g->begin=g->end=0;
    if(g->head>g->maxhead)g->maxhead=g->head;
    if(g->offset>g->maxoffset)g->maxoffset=g->offset;
    if(head<g->maxhead-LOGSIZE)return -1;
    if(head<g->head && g->maxoffset-g->hist[head%LOGSIZE].offset>MASKSIZE)return -1;
    while(g->head>head){
        change ch=g->hist[--g->head%LOGSIZE];
        word *p=row(g,ch.x);
        while(g->offset>ch.offset){
            word old=g->bits[--g->offset%MASKSIZE];
            int i=(int)g->bits[--g->offset%MASKSIZE];
            p[i]=old;
        }
        if(g->count[ch.x]==1)g->nfix--;
        if(ch.sz==1)g->nfix++;
        g->count[ch.x]=ch.sz;
        g->dep[ch.x]=ch.dep;
    }
    return 0;
}
static int spread(sys*g,int cap){
    int w=g->w;
    word next[1024];
    word tmp[16][1024];
    while(g->begin<g->end){
        int x=g->q[g->begin++ % g->n];
        g->in[x]=0;
        word *a=row(g,x);
        int id=first(a,w);
        if(id<0)return x;
        int ready[16]={0};
        for(int i=0;i<g->r;i++){
            int y=x^(1<<i),d=g->wt[i],k=0;
            if(g->count[x]>1 && g->count[y]==1)continue;
            word *p=row(g,y), *b=ball(g,id,d);
            if(g->count[x]>1 && ready[d])b=tmp[d];
            else if(g->count[x]>1){
                memcpy(tmp[d],b,sizeof(word)*w);b=tmp[d];ready[d]=1;
                for(int j=id/64;j<w;j++){
                    word wj=a[j];
                    if(j==id/64)wj&=wj-1;
                    while(wj){
                        int z=64*j+__builtin_ctzll(wj);
                        wj&=wj-1;
                        word *v=ball(g,z,d);
                        for(int h=0;h<w;h++)b[h]|=v[h];
                    }
                }
            }
            for(int j=0;j<w;j++){
                next[j]=p[j]&b[j];
                k+=__builtin_popcountll(next[j]);
            }
            if(k==g->count[y])continue;
            int dep=g->dep[x]>g->dep[y]?g->dep[x]:g->dep[y];
            replace(g,y,dep,next,k);
            if(!k)return y;
            if(k<=cap)enqueue(g,y);
        }
    }
    return -1;
}
static int pick(sys*g,int x,int mode){
    word *a=row(g,x);
    int b=-1,w=g->w;
    double best=-1e99;
    for(int j=0;j<w;j++){
        word wj=a[j];
        while(wj){
            int z=64*j+__builtin_ctzll(wj);
            wj&=wj-1;
            double score=(mode&2?0.35:0.00001)*rnd(g)/4294967296.;
            int ok=1;
            for(int i=0;i<g->r;i++){
                int y=x^(1<<i);
                if(g->count[y]<=1)continue;
                word *p=row(g,y), *q=ball(g,z,g->wt[i]);
                int ct=0;
                for(int h=0;h<w;h++)ct+=__builtin_popcountll(p[h]&q[h]);
                if(!ct){ok=0;break;}
                if(mode&1)score+=log((double)ct);
                else score+=(double)ct/g->count[y];
            }
            if(ok&&score>best){b=z;best=score;}
        }
    }
    return b;
}
EXPORT int bitsolve(int n,int m,int r,int *width, word *domains, word *balls, int *counts,
                    int *order,int *out,int seed, int cap, int mode,int maxsec,int *info){
    sys mem={0}, *g=&mem;
    double stop=clock()/(double)CLOCKS_PER_SEC+maxsec;
    g->n=n;g->m=m;g->w=(m+63)/64;g->r=r;g->wt=width;g->count=counts;
    g->domains=domains;g->balls=balls;g->state=(unsigned)seed+101;
    g->q=calloc(n,sizeof(int));g->in=calloc(n,sizeof(int));
    g->dep=calloc(n,sizeof(int));
    g->hist=calloc(LOGSIZE,sizeof(change));
    g->bits=calloc(MASKSIZE,sizeof(word));
    g->stack=calloc(n+1,sizeof(branch));
    if(!g->q||!g->in||!g->dep||!g->hist||!g->bits||!g->stack||g->w>1024||n!=(1<<r))return -5;
    for(int i=0;i<r;i++)if(width[i]>=16)return -5;
    for(int i=0;i<n;i++){
        int x=order[i];
        if(counts[x]<=cap)enqueue(g,x);
        if(counts[x]==1)g->nfix++;
    }
    int fail=spread(g,cap);
    int current=-2,scan=0;
    int fix0=g->nfix;
    if(mode<0){
        free(g->q);free(g->in);free(g->stack);free(g->dep);free(g->hist);free(g->bits);
        return fail;
    }
    word one[1024];
    g->logging=1;
    int maxscan=0;
    for(;;){
        if((g->steps+g->errors)%128==0&&clock()/(double)CLOCKS_PER_SEC>stop){fail=-2;break;}
        if(fail>=0){
            int dep=g->dep[fail];
            if(!dep || ++g->errors>30000)break;
            branch br=g->stack[dep];
            if(rewind_to(g,br.head)<0){fail=-3;break;}
            g->depth=dep-1;scan=br.scan;
            memcpy(one,row(g,br.x),sizeof(word)*g->w);
            one[br.z/64]&=~(1ULL<<(br.z%64));
            replace(g,br.x,g->depth,one,counts[br.x]-1);
            enqueue(g,br.x);
            fail=spread(g,cap);
            continue;
        }
        while(scan<n && counts[order[scan]]==1)scan++;
        if(scan>maxscan)maxscan=scan;
        if(scan==n)break;
        int x=order[scan];
        current=x;
        int z=pick(g,x,mode);
        if(z<0){
            int dep=g->dep[x];
            for(int i=0;i<r;i++)if(g->dep[x^(1<<i)]>dep)dep=g->dep[x^(1<<i)];
            memset(one,0,sizeof(word)*g->w);replace(g,x,dep,one,0);fail=x;continue;
        }
        g->stack[++g->depth]=(branch){x,z,scan,g->head};
        memset(one,0,sizeof(word)*g->w);
        one[z/64]=1ULL<<(z%64);
        replace(g,x,g->depth,one,1);
        ++g->steps;
        enqueue(g,x);
        fail=spread(g,cap);
    }
    for(int x=0;x<n;x++)out[x]=g->count[x]==1?first(row(g,x),g->w):-1;
    free(g->q);free(g->in);
    free(g->stack);free(g->dep);free(g->hist);free(g->bits);
    info[0]=fix0;info[1]=g->nfix;info[2]=g->steps;info[3]=g->end;info[4]=current;info[5]=scan;
    info[6]=maxscan;info[7]=g->depth;info[8]=g->errors;
    return fail;
}

/* For small, nonconvex subsets, verify all ambient pairs explicitly. */
EXPORT long long pairs64(int n,const word*x,const word*y,int *a,int *b){
    long long bad=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
        if(__builtin_popcountll(x[i]^x[j])<__builtin_popcountll(y[i]^y[j])){
            if(!bad){*a=i;*b=j;}
            ++bad;
        }
    return bad;
}
EXPORT int reject64(int n,const word*x,const word*y,int *e,int cap){
    int bad=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        int d=__builtin_popcountll(x[i]^x[j]);
        if(d<__builtin_popcountll(y[i]^y[j])){
            e[3*bad]=i;e[3*bad+1]=j;e[3*bad+2]=d;
            if(++bad>=cap)return bad;
        }
    }
    return bad;
}
