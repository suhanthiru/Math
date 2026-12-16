/* Focused stochastic repair for sparse holes. The heuristic has no role in
   certificate verification. Build as a shared library with POPCNT enabled. */
#include "bitsolve.c"
typedef struct {
  sys g;
  int *z,*where,*active,*age,ne;
  unsigned short *penalty;
  const word *label;
} walk;
static inline int key(walk *t,int x,int i) {
    return i*(t->g.n/2)+((x>>(i+1))<<i)+(x&((1<<i)-1));
}
static inline int close_enough(walk *t,int u,int v,int i) {
    return __builtin_popcountll(t->label[u]^t->label[v])<=t->g.wt[i];
}
static void change_value(walk*t,int x,int z){
    t->z[x]=z;
    for(int i=0;i<t->g.r;i++){
        int y=x^(1<<i),v=t->z[y];
        if(v<0)continue;
        int j=key(t,x,i),p=t->where[j];
        if(!close_enough(t,z,v,i)){
            if(!p){t->active[t->ne]=j;t->where[j]=++t->ne;}
        }else if(p){
            int back=t->active[--t->ne];
            t->active[p-1]=back;t->where[back]=p;
            t->where[j]=0;
        }
    }
}
static inline int lower(walk *t,int j){
    int h=j%(t->g.n/2);
    int i=j/(t->g.n/2);
    return h+(h&~((1<<i)-1));
}
static inline void scan(walk*t,int x,int pivot,int mode,int step,int*best,int*who,int*val,int*ties) {
    sys*g=&t->g;
    if(g->count[x]<2 && t->z[x]>=0)return;
    int nb[64],pen[64],d[64],all=0,m=0;
    word lab[64];
    int z0=t->z[x];
    for(int i=0;i<g->r;i++){
        int y=x^(1<<i),v=t->z[y];
        if(v<0)continue;
        int j=key(t,x,i);
        pen[m]=1+t->penalty[j];d[m]=g->wt[i];lab[m]=t->label[v];nb[m]=v;
        if(t->where[j])all+=pen[m];
        m++;
    }
    int target=pivot<0?-1:t->z[x^(1<<pivot)];
    word *R=row(g,x);
    int tabu=step-t->age[x]<4 && step>4 ?2:0;
    for(int j=0;j<g->w;j++){
        word w=R[j];
        if(mode&1 && target>=0)w&=ball(g,target,g->wt[pivot])[j];
        while(w){
            int z=64*j+__builtin_ctzll(w);w&=w-1;
            if(z==z0)continue;
            word a=t->label[z];
            int cost=tabu-all;
            for(int i=0;i<m;i++){
                int excess=__builtin_popcountll(a^lab[i])-d[i];
                if(excess>0)cost+=pen[i]*((mode&2)?(excess+1)/2:1);
                if(cost>*best)break;
            }
            if(cost<=*best){
                if(cost<*best)*ties=0;
                if((int)(rnd(g)%(++*ties))==0){*who=x;*val=z;}
                *best=cost;
            }
        }
    }
}
EXPORT int walk_repair(int n,int m,int r,int *width,word *domains,word *balls,int *counts,
                word *labels,int *input,int *result,int seed,int mode,int maxsteps,int seconds,int *stats){
    walk W={0},*t=&W;sys*g=&t->g;
    if(r>60||n!=(1<<r))return -1;
    g->n=n;g->m=m;g->w=(m+63)/64;g->r=r;g->wt=width;g->count=counts;
    g->domains=domains;g->balls=balls;g->state=seed+211;
    int ec=r*n/2;
    t->age=calloc(n,sizeof(int));
    t->where=calloc(ec,sizeof(int));t->active=malloc(ec*sizeof(int));
    t->penalty=calloc(ec,sizeof(unsigned short));t->label=labels;
    t->z=malloc(n*sizeof(int));
    if(!t->age||!t->where||!t->active||!t->penalty||!t->z)return -2;
    memcpy(t->z,input,n*sizeof(int));
    for(int x=0;x<n;x++)if(input[x]>=0)change_value(t,x,t->z[x]);
    stats[0]=t->ne;
    for(int x=0;x<n;x++)if(input[x]<0){
        int b=9999999,y=-1,z=-1,u=0;scan(t,x,-1,mode,0,&b,&y,&z,&u);
        if(y<0)return -3;
        change_value(t,x,z);
    }
    int best=t->ne,prev=0;
    stats[1]=best;
    memcpy(result,t->z,n*sizeof(int));
    double stop=clock()/(double)CLOCKS_PER_SEC+seconds;
    int step=0,awards=0;
    for(step=1;t->ne && step<=maxsteps;step++){
        if((step%2048)==0 && clock()/(double)CLOCKS_PER_SEC>=stop)break;
        int a=t->active[rnd(g)%t->ne];
        int i=a/(n/2);
        int x=lower(t,a),v=x^(1<<i);
        int b=99999999,y=-1,z=-1,u=0;
        int local=mode;
        if((rnd(g)%100)<8)local^=1;
        scan(t,x,i,local,step,&b,&y,&z,&u);
        scan(t,v,i,local,step,&b,&y,&z,&u);
        if(y<0)continue;
        if(b>=0){
            if(t->penalty[a]<256)t->penalty[a]++;
            awards++;
            if(b>0 && (rnd(g)&7)!=0)continue;
        }
        change_value(t,y,z);
        t->age[y]=step;
        if(t->ne<best){
            best=t->ne;prev=step;
            memcpy(result,t->z,n*sizeof(int));
        }
        if(t->ne>best*4+30 || step-prev>=2000000){
            memset(t->where,0,ec*sizeof(int));t->ne=0;
            memcpy(t->z,result,n*sizeof(int));
            memset(t->penalty,0,ec*sizeof(unsigned short));
            for(int x1=0;x1<n;x1++)change_value(t,x1,t->z[x1]);
            prev=step;
        }
    }
    stats[2]=best;stats[3]=step;stats[4]=prev;stats[5]=t->ne;stats[6]=awards;
    free(t->age);free(t->where);free(t->active);free(t->penalty);free(t->z);
    return best;
}
