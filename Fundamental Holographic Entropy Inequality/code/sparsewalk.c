/* Search an arbitrary finite-list contracted-label problem. */
#include "gridsolve.c"
static void propagate_sparse(ctx*g){
    while(g->st<g->en){
        int x=g->queue[g->st++%g->n];
        g->in[x]=0;
        if(!g->C[x])continue;
        int *a=g->list+g->starts[x];
        for(int i=g->offset[x];i<g->offset[x+1];i++){
            nb h=g->N[i];int y=h.y;
            if(!g->C[y]||(g->C[x]>1&&g->C[y]==1))continue;
            int *b=g->list+g->starts[y],count=0;
            for(int k=0;k<g->C[y];k++){
                int z=b[k];
                for(int j=0;j<g->C[x];j++)if(dist(g,z,a[j])<=h.d){b[count++]=z;break;}
            }
            if(count<g->C[y]){
                g->C[y]=count;
                if(!count)g->fails++;
                else if(count<=g->cap)enqueue(g,y);
            }
        }
    }
}
EXPORT int start_sparse(int n,int ne,edge*E,int *C,int *S,int *L,int nw,word *P,
                        int *order,int *out,int seed,int mode,int cap,int*stats){
    ctx box={0},*g=&box;
    g->n=n;g->ne=ne;g->E=E;g->C=C;g->list=L;g->starts=S;g->P=P;g->nw=nw;g->seed=seed+31;g->cap=cap;
    int rc=init(g);if(rc)return rc;
    g->queue=malloc(n*sizeof(int));g->in=calloc(n,sizeof(int));
    if(!g->queue||!g->in)return -4;
    // Incoming lists have had a complete arc consistency pass already.
    for(int j=0;j<n;j++){
        int x=order[j];
        if(C[x]<=1)continue;
        int *p=L+S[x],best=-1;
        double high=-1e99;
        for(int k=0;k<C[x];k++){
            int z=p[k];
            double score=rand32(g)/4294967296.*((mode&2)?.35:.0001);
            for(int i=g->offset[x];i<g->offset[x+1];i++){
                nb h=g->N[i];int y=h.y;
                if(C[y]<=1)continue;
                int *q=L+S[y],allowed=0;
                for(int a=0;a<C[y];a++)allowed+=dist(g,z,q[a])<=h.d;
                if(!allowed){score=-1e90;break;}
                score+=(mode&1)?log((double)allowed):(double)allowed/C[y];
            }
            if(score>high){high=score;best=k;}
        }
        if(best<0)return -10;
        p[0]=p[best];C[x]=1;enqueue(g,x);g->guesses++;
        propagate_sparse(g);
    }
    for(int x=0;x<n;x++)out[x]=C[x]?L[S[x]]:-1;
    stats[0]=g->fails;stats[1]=g->guesses;stats[2]=g->en;
    free(g->N);free(g->offset);free(g->queue);free(g->in);
    return 0;
}
EXPORT int fix_sparse(int n,int ne,edge*E,int *C,int *S,int *L,int nw,word *P,
                      int *input,int *result,int seed,int mode,int maxsteps,int seconds,int*stats){
    return do_improve(n,0,ne,E,C,NULL,NULL,nw,P,input,result,seed,mode,maxsteps,seconds,stats,S,L);
}
