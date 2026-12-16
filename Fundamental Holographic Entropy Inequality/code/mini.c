/* Arc consistency for a subproblem over a subset of the output slots. */
#include "sparsebox.c"
static inline double secs(void){return (double)clock()/CLOCKS_PER_SEC;}
#define CW 128
#define CACHE 65536
typedef struct {
    int n,m,w,ne,*idx,*at,*next,first,last,*where,*base;
    unsigned *nb,seed;
    unsigned char*in,*valid,*length;
    W *dom,*cache,*neigh,*L;
    long long rounds,updates,calls;
    double end;
} Mini;

static inline int pc(W x){return __builtin_popcountll(x);}
static inline int count(Mini*g,const W *d){
    int n=0;
    for(int i=0;i<g->w;i++)n+=pc(d[i]);
    return n;
}
static inline int has(const W*d,int k){return (d[k>>6]>>(k&63))&1;}
static inline W* domainAt(Mini*g,int x){return g->dom+(size_t)g->w*x;}
static inline W* ballAt(Mini*g,int d,int k){return g->neigh+((size_t)d*g->m+k)*g->w;}
static inline void insert(Mini*g,int x){
    if(g->in[x])return;
    g->in[x]=1;g->next[g->last++%g->n]=x;
}
static inline int shrink(int w,W*d,const W*b){
    W change=0,total=0;
    for(int j=0;j<w;j++){
        W a=d[j],z=a&b[j];change|=a^z;total|=z;d[j]=z;
    }
    return total?(change!=0):-1;
}
static inline W* dilation(Mini*g,W*d){
    int w=g->w;W h=UINT64_C(0x84222325cbf29ce4);
    for(int i=0;i<w;i++)h=(h^d[i])*UINT64_C(0x100000001b3);
    int idx=(h^(h>>32)^(h>>16))&(CACHE-1);
    W*r=g->cache+(size_t)idx*7*w;
    if(g->valid[idx]&&!memcmp(d,r,w*sizeof(W)))return r;
    memcpy(r,d,w*sizeof(W));g->valid[idx]=1;
    memset(r+w,0,6*w*sizeof(W));g->calls++;
    for(int j=0;j<w;j++){
        W v=d[j];
        while(v){
            int y=(j<<6)+__builtin_ctzll(v);v&=v-1;
            for(int b=1;b<=6;b++){
                W*a=ballAt(g,b,y),*t=r+b*w;
                for(int k=0;k<w;k++)t[k]|=a[k];
            }
        }
    }
    return r;
}
static int ac(Mini*g){
    int n=g->n,w=g->w;
    while(g->first<g->last){
        int x=g->next[g->first++%n];g->in[x]=0;
        W*d=domainAt(g,x);
        W*r=dilation(g,d);
        for(int j=g->idx[x];j<g->idx[x+1];j++){
            unsigned a=g->nb[j];int y=a>>3,h=a&7;
            W*b=domainAt(g,y);
            int ch=shrink(w,b,r+h*w);
            if(ch<0){
                fprintf(stderr,"failed %d -> %d distance %d after %lld pops at %.1f\n",x,y,h,g->rounds,secs());fflush(stderr);
                return -y-3;
            }
            if(ch){insert(g,y);g->updates++;}
        }
        g->rounds++;
        if(g->rounds%500000==0){
            fprintf(stderr,"ac %lld queue %d changes %lld misses %lld time %.1f\n",g->rounds,g->last-g->first,g->updates,g->calls,secs());fflush(stderr);
            if(secs()>g->end)return -2;
        }
    }
    g->first=g->last=0;return 0;
}

API int minisolve(int n,int m,int w,int ne,Edge*e,int k,int width,unsigned char*D,
              W*filter,W*par,W*neigh,W*L,int*base,W*dom,int*Z,int seed,int phase,int limit,int*stats){
    if(w>CW)return -1;
    Mini a={0},*g=&a;int rc=-1;
    g->n=n;g->m=m;g->w=w;g->ne=ne;g->neigh=neigh;g->base=base;g->dom=dom;g->L=L;g->seed=seed+171;
    g->idx=calloc(n+1,sizeof(int));g->at=calloc(n,sizeof(int));
    g->nb=malloc(2*(size_t)ne*sizeof(unsigned));g->in=calloc(n,1);g->next=malloc(n*sizeof(int));
    g->cache=malloc((size_t)CACHE*7*w*sizeof(W));g->valid=calloc(CACHE,1);
    if(!g->idx||!g->at||!g->nb||!g->in||!g->next||!g->cache||!g->valid)goto out;
    for(int j=0;j<ne;j++){g->idx[e[j].a+1]++;g->idx[e[j].b+1]++;}
    for(int i=1;i<=n;i++)g->idx[i]+=g->idx[i-1];
    for(int j=0;j<ne;j++){
        int x=e[j].a,y=e[j].b,h=e[j].d;
        g->nb[g->idx[x]+g->at[x]++]=(y<<3)+h;
        g->nb[g->idx[y]+g->at[y]++]=(x<<3)+h;
    }
    int fixed=0,invalid=0;
    long long choices=0;
    for(int x=0;x<n;x++){
        W*r=domainAt(g,x);
        memcpy(r,par+(pc(L[base[x]])&1)*w,w*sizeof(W));
        for(int j=0;j<k;j++){
            int h=D[(size_t)x*k+j];
            if(h==width-1)continue;
            W*b=filter+((size_t)j*width+h)*w;
            for(int i=0;i<w;i++)r[i]&=b[i];
        }
        int z=count(g,r);
        if(!z){rc=-x-3;goto out;}
        fixed+=z==1;
        invalid+=!has(r,base[x]);choices+=z;
        insert(g,x);
    }
    fprintf(stderr,"initial %d fixed %d invalid %d choices %lld sec %.2f\n",n,fixed,invalid,choices,secs());fflush(stderr);
    g->end=secs()+limit;
    rc=ac(g);
    if(rc)goto out;
    choices=fixed=invalid=0;
    for(int x=0;x<n;x++){
        W*r=domainAt(g,x);
        int z=count(g,r);fixed+=z==1;choices+=z;invalid+=!has(r,base[x]);
    }
    fprintf(stderr,"after %d fixed %d invalid %d choices %lld sec %.2f\n",n,fixed,invalid,choices,secs());fflush(stderr);
    stats[0]=fixed;stats[1]=invalid;
out:
    free(g->idx);free(g->at);free(g->nb);free(g->in);free(g->next);free(g->cache);free(g->valid);return rc;
}
