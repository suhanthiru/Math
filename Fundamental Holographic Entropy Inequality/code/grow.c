/* Exploratory propagation from defects of an almost feasible assignment.
   The original values away from the affected region remain tentative. */
#include "hugewave.c"
static inline double sec(void){return (double)clock()/CLOCKS_PER_SEC;}
typedef struct {
    Huge h; int *Z,*todo,*item;int first,count,bound,changes,decisions,stops,maxcount;
    int phase,timeout;
} Grow;
static void enqueue(Grow*v,int x){
    Box*g=&v->h.s.b;
    if(!v->item[x]&&g->C[x]>1){
        v->todo[(v->first+v->count)%g->n]=x;v->count++;v->item[x]=1;
        if(v->count>v->maxcount)v->maxcount=v->count;
    }
}
static int checklive(Grow*v,int x){
    Box*g=&v->h.s.b;int z=v->Z[x];int count=0;
    for(int j=g->offset[x];j<g->offset[x+1];j++){
        Neighbor a=g->nb[j]; int y=a.x;
        if(g->C[y]&&dist(g,z,v->Z[y])>a.d){
            count++;
            if(g->C[x]==1)enqueue(v,y);
        }
    }
    if(count)enqueue(v,x);
    return count;
}
static void commit(Grow*v){
    Huge*h=&v->h;Search*s=&h->s;Box*g=&s->b;
    for(int j=0;j<s->nt;j++){
        int x=s->history[j].x;
        if(g->C[x]==1){
            int y=domain(g,x)[0];
            if(v->Z[x]!=y){v->changes++;v->Z[x]=y;}
        }
    }
    for(int j=0;j<s->nt;j++){
        int x=s->history[j].x;
        if(g->C[x]==1)checklive(v,x);
        else if(g->C[x]>1&&(v->phase&4)){
            int k=0,t=v->Z[x],*D=domain(g,x);
            while(k<g->C[x]&&D[k]!=t)k++;
            if(k==g->C[x])enqueue(v,x);
        }
    }
    s->nt=0;
}
static void solveone(Grow*v,int x){
    Huge*h=&v->h;Search*s=&h->s;Box*g=&s->b;
    int mode=h->mode;
    int tries=0,ignore[24];int old=v->Z[x],ne=0;
    for(int i=g->offset[x];i<g->offset[x+1];i++){
        Neighbor a=g->nb[i];
        if(g->C[a.x]!=0&&dist(g,old,v->Z[a.x])>a.d)ne++;
    }
    if(!ne&&!(v->phase&4))return;
    v->decisions++;g->guesses++;
    for(;tries<20;tries++){
        int n=g->C[x],*D=domain(g,x);
        if(n>g->K){n=refine(h,x,-1,0,g->m);D=g->possible;}
        int best=-1;double score0=-1e99;
        for(int j=0;j<n;j++){
            int z=D[j],ok=1;
            for(int k=0;k<tries;k++)if(ignore[k]==z){ok=0;break;}
            if(!ok)continue;
            int cost=0,strict=0,moves=0;
            double support=0;
            for(int i=g->offset[x];i<g->offset[x+1];i++){
                Neighbor a=g->nb[i];int y=a.x,u=g->C[y];
                if(!u)continue;
                int d=dist(g,z,v->Z[y])-a.d;
                if(d>0){
                    if(u==1){ok=0;break;}
                    cost+=v->item[y]?((mode&1)?0:2):4;
                    moves++;
                }else if(d<0)strict++;
                if(u>1&&u<=g->K){
                    int k=0,*r=domain(g,y);
                    for(int h=0;h<u;h++)k+=dist(g,z,r[h])<=a.d;
                    if(!k){ok=0;break;}
                    support+=log(1.0*k/u);
                }
            }
            if(!ok)continue;
            double sc=-cost+strict*0.08-(mode&8?0.06:0.19)*dist(g,z,old)+(mode&2?1.5:0.21)*support;
            if(z==old&&ne>0)sc-=(mode&16)?10:0.42;
            if(!moves)sc+=20;
            sc+=random32(g)/4294967296.*((mode&4)?2.25:0.16);
            if(sc>score0){score0=sc;best=z;}
        }
        if(best<0)break;
        int rc=make(h,x,best,0);
        if(!rc){commit(v);return;}
        rewind_to(s,0);ignore[tries]=best;h->reject++;
    }
    g->C[x]=0;v->stops++;
}
API int grow(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*Z,int seed,int mode,int cap,int effort,int phase,int bound,int duration,int*stats){
    Grow V={0};Grow*v=&V;Huge*h=&v->h;Search*s=&h->s;Box*g=&s->b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    v->Z=Z;v->phase=phase;g->seed=seed+85101;g->cap=cap;h->effort=effort;h->mode=mode;h->skip=0;
    v->todo=malloc(n*sizeof(int));v->item=calloc(n,sizeof(int));
    s->limit=n*10;
    s->history=malloc((size_t)(s->limit+1)*sizeof(Undo));
    if(!v->todo||!v->item||!s->history){rc=-9;goto out;}
    for(int i=0;i<n;i++){
        if(C[i]==1)s->single++;
        if(C[i]<=cap&&(phase&1))push(g,i);
    }
    rc=spreadall(h,0);if(rc)goto out;
    s->nt=0;
    for(int x=0;x<n;x++){
        if(C[x]==1&&Z[x]!=domain(g,x)[0]){v->changes++;Z[x]=domain(g,x)[0];}
    }
    for(int j=0;j<ne;j++)if(dist(g,Z[e[j].a],Z[e[j].b])>e[j].d){
        enqueue(v,e[j].a);enqueue(v,e[j].b);
    }
    fprintf(stderr,"initial singletons %d queue %d edits %d sec %.2f\n",s->single,v->count,v->changes,sec());fflush(stderr);
    double stop=sec()+duration;
    int steps=0;
    while(v->count&&v->decisions<bound&&sec()<stop){
        int j=(phase&2)?(random32(g)%v->count):0;
        int u=(v->first+j)%n;int x=v->todo[u];
        v->todo[u]=v->todo[v->first];v->first=(v->first+1)%n;v->count--;v->item[x]=0;
        if(C[x]<=1)continue;
        solveone(v,x);steps++;
        if(!(steps%4000)||steps<12){
            fprintf(stderr,"grow %d x %d queue %d changes %d guesses %d stops %d seconds %.2f\n",steps,x,v->count,v->changes,v->decisions,v->stops,sec());fflush(stderr);
        }
    }
    stats[0]=v->changes;stats[1]=v->count;stats[2]=v->stops;stats[3]=v->decisions;stats[4]=v->maxcount;stats[5]=h->reject;
out:
    free(v->todo);free(v->item);free(s->history);release(g);return rc;
}
