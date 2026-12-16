/* Lazy extension heuristic for a weighted cube into a finite set of labels.
   Bounded propagation. Record a small inconsistent part under the current
   decisions. A negative result requires a separate replay.
*/
#include "bitsolve.c"
typedef struct {int x,y,link,prev;} cause;
typedef struct {
   sys s;
   const word *original;
   const int *base;
   int *last, *path, *used, *dirty, *out, *err, *fix, *mark;
   int top, max, nl, hi, bad, limit,ecount, edgecap, failed, nord, guesses, firstbad;
   cause *log;
} chk;
static void touch(chk*T,int x){
    if(!T->used[x]){
        T->used[x]=1;
        T->dirty[T->nl++]=x;
    }
}
static void attach(chk*T,int x,int y){
    if(T->top+1>=T->max){T->failed=-3;return;}
    touch(T,x);
    T->log[++T->top]=(cause){x,y,T->last[y],T->last[x]};
    T->last[x]=T->top;
}
static void begin_conflict(chk*T,int x){
    if(!T->bad)T->firstbad=x;
    if(T->bad++<T->limit)T->err[T->bad-1]=T->last[x];
}
static void trace(chk*T){
    for(int i=0;i<T->bad && i<T->limit;i++){
        int k=T->err[i];
        if(k)T->path[k]=1;
    }
    for(int j=T->top;j>0;j--)if(T->path[j]){
        cause h=T->log[j];
        if(h.prev)T->path[h.prev]=1;
        if(h.link)T->path[h.link]=1;
        if(T->ecount>=T->edgecap){T->failed=-4;return;}
        int *p=T->out+2*T->ecount++;
        p[0]=h.x;p[1]=h.y;
    }
}
static void leaves(chk*T){
    int *stack=calloc(T->top+2,sizeof(int));
    if(!stack){T->failed=-5;return;}
    for(int step=1;step<=T->bad && step<=T->limit;step++){
        int k=T->err[step-1];
        if(!k)continue;
        int nc=0;
        stack[nc++]=k;T->path[k]=step;
        while(nc>0){
            k=stack[--nc];
            cause h=T->log[k];
            for(int i=0;i<2;i++){
                int v=i?h.y:h.x;
                int link=i?h.link:h.prev;
                if(link){
                    if(T->path[link]!=step){T->path[link]=step;stack[nc++]=link;}
                }else if(T->fix[v] && T->mark[v]!=step){
                    T->mark[v]=step;
                    if(T->ecount>=T->edgecap){T->failed=-4;free(stack);return;}
                    int *p=T->out+2*T->ecount++;
                    p[0]=v;p[1]=T->fix[v]-1;
                }
            }
        }
        if(T->ecount>=T->edgecap){T->failed=-4;free(stack);return;}
        int *p=T->out+2*T->ecount++;
        p[0]=-1;p[1]=-1;
    }
    free(stack);
}
static void flow(chk*T,int cap){
    sys*g=&T->s;
    int w=g->w;
    word tmp[16][1024],next[1024];
    while(g->begin<g->end&&!T->failed&&T->bad<T->limit){
        int x=g->q[g->begin++ % g->n];
        g->in[x]=0;
        if(!g->count[x])continue;
        word *a=row(g,x);
        int id=first(a,w);
        if(id<0){T->failed=-9;return;}
        int ready[16]={0};
        for(int i=0;i<g->r;i++){
            int y=x^(1<<i),d=g->wt[i],k=0;
            if(!g->count[y])continue;
            if(g->count[x]>1 && g->count[y]==1)continue;
            word *p=row(g,y),*b=ball(g,id,d);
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
            attach(T,y,x);
            if(T->failed)return;
            if(!k){begin_conflict(T,y);g->count[y]=0;continue;}
            memcpy(p,next,w*sizeof(word));g->count[y]=k;
            if(k==1)g->nfix++;
            if(k<=cap)enqueue(g,y);
        }
    }
}
EXPORT int separate(int n,int m,int r,int *width,word *domains,word *balls,int *counts,
                    const word *original,const int*base,int *order,int *out,
                    const int*ids,const int *values,int nset,
                    int seed,int cap,int mode,int *events,int maxedges,int maxbad,
                    int maxguess,int *info){
    chk G={0},*T=&G;
    sys *g=&T->s;
    g->n=n;g->m=m;g->w=(m+63)/64;g->r=r;g->wt=width;g->count=counts;
    g->domains=domains;g->balls=balls;g->state=(unsigned)seed+101;
    g->in=calloc(n,sizeof(int));g->q=calloc(n,sizeof(int));
    T->max=n*14+1;
    T->original=original;T->base=base;
    T->path=calloc(T->max,sizeof(int));T->log=calloc(T->max,sizeof(cause));
    T->limit=maxbad;T->err=calloc(maxbad,sizeof(int));T->last=calloc(n,sizeof(int));
    T->used=calloc(n,sizeof(int));T->dirty=calloc(n,sizeof(int));
    T->fix=calloc(n,sizeof(int));T->mark=calloc(n,sizeof(int));
    T->out=events;T->edgecap=maxedges;
    if(g->w>1024||n!=(1<<r)||!g->in||!g->q||!T->path||!T->log||!T->last||!T->err||!T->used||!T->dirty||!T->mark||!T->fix)return -7;
    for(int i=0;i<r;i++)if(width[i]>15)return -7;
    for(int k=0;k<nset;k++){
        int x=ids[k],z=values[k];
        if(counts[x]==1)continue;
        word *p=row(g,x);
        if(!((p[z/64]>>(z%64))&1)){T->failed=-8;break;}
        touch(T,x);
        T->fix[x]=z+1;
        memset(p,0,g->w*sizeof(word));p[z/64]=1ULL<<(z%64);
        counts[x]=1;enqueue(g,x);
    }
    flow(T,cap);
    int stop=T->bad;
    int scan=0;
    for(;scan<n && !T->failed && (T->bad==0||((mode&8)&&T->bad<T->limit)) && T->guesses<maxguess;scan++){
        int x=order[scan];
        if(counts[x]<=1)continue;
        int z=pick(g,x,mode);
        if(z<0){
            for(int i=0;i<r;i++)if(counts[x^(1<<i)])attach(T,x,x^(1<<i));
            begin_conflict(T,x);
            counts[x]=0;continue;
        }
        touch(T,x);
        T->last[x]=0;T->fix[x]=z+1;
        word *p=row(g,x);
        memset(p,0,g->w*sizeof(word));p[z/64]=1ULL<<(z%64);
        counts[x]=1;enqueue(g,x);T->guesses++;
        flow(T,cap);
    }
    if(!T->failed&&T->bad&&!(mode&16)){
        if(mode&4)leaves(T);else trace(T);
    }
    if(!T->failed&&(!T->bad||(mode&16))&&scan==n){
        for(int x=0;x<n;x++)out[x]=counts[x]?first(row(g,x),g->w):-1;
    }
    for(int j=0;j<T->nl;j++){
        int x=T->dirty[j];
        memcpy(row(g,x),original+(size_t)x*g->w,g->w*sizeof(word));
        counts[x]=base[x];
    }
    info[0]=stop;info[1]=T->bad;info[2]=T->guesses;info[3]=T->nl;info[4]=T->top;
    info[5]=scan;info[6]=T->firstbad;info[7]=g->nfix;
    free(T->last);free(T->path);free(T->log);free(T->dirty);free(T->used);free(T->err);free(T->fix);free(T->mark);free(g->in);free(g->q);
    return T->failed?T->failed:T->ecount;
}
