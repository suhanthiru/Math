#include "sparsebox.c"
#include <time.h>
typedef struct {
   Box *g; Edge *e; int *out,*Z,*age,*where,*active,*wt;
   int best,high,bad,mode,step;
} Local;
static void update(Local*t,int x,int z){
    Box*g=t->g;
    t->Z[x]=z;
    for(int i=g->offset[x];i<g->offset[x+1];i++){
        Neighbor h=g->nb[i];int p=t->Z[h.x];
        if(p<0)continue;
        int j=h.e,a=t->where[j];
        if(dist(g,z,p)>h.d){
            if(!a){t->active[t->bad++]=j;t->where[j]=t->bad;}
        }else if(a){
            int b=t->active[--t->bad];t->active[a-1]=b;
            t->where[b]=a;t->where[j]=0;
        }
    }
}
typedef struct {int score,x,z,tie;} Move;
static void propose(Local*t,int x,int target,int rad,Move*h,int mode){
    Box*g=t->g;
    if(g->C[x]<2 && t->Z[x]>=0)return;
    int m=0,score0=0,near=-1,rr=100;
    int nb[128],cost[128],lim[128];
    for(int i=g->offset[x];i<g->offset[x+1];i++){
        Neighbor o=g->nb[i];int y=t->Z[o.x];if(y<0)continue;
        if(o.d<rr){near=y;rr=o.d;}
        nb[m]=y;lim[m]=o.d;cost[m]=1+t->wt[o.e];
        if(t->where[o.e])score0-=cost[m];
        m++;
    }
    int *D=domain(g,x),a=g->C[x],implicit=(a>g->K);
    if(implicit){
        D=g->possible;
        if(target>=0 && ((mode&1)||rr>=rad))a=ball(g,&target,1,rad);
        else if(near>=0)a=ball(g,&near,1,rr);
        else a=pins(g,x,D,g->m);
    }
    if(t->step>5&&t->step-t->age[x]<4)score0+=2;
    int before=h->tie;
    for(int pass=0;pass<=1;pass++){
        for(int j=0;j<a;j++){
            int z=D[j];
            if(z==t->Z[x])continue;
            if(implicit&&!pass&&!can(g,x,z))continue;
            if(!pass&&(mode&1)&&target>=0&&dist(g,target,z)>rad)continue;
            int sc=score0;
            for(int i=0;i<m;i++){
                int d=dist(g,z,nb[i])-lim[i];
                if(d>0)sc+=cost[i]*((mode&2)?(d+1)/2:1);
                if(sc>h->score)break;
            }
            if(sc<=h->score){
                if(sc<h->score)h->tie=0;
                if(random32(g)%(++h->tie)==0){h->x=x;h->z=z;}
                h->score=sc;
            }
        }
        if(t->Z[x]>=0||h->tie!=before||!implicit)break;
        a=pins(g,x,D,g->m);
    }
}
API int descend(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*input,int*out,int*order,int seed,int mode,int maxsteps,int seconds,int*stats){
    Box b={0};Box*g=&b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->seed=seed+12345;
    Local y={0};Local*t=&y;
    t->g=g;t->e=e;t->mode=mode;
    t->active=malloc(ne*sizeof(int));t->where=calloc(ne,sizeof(int));t->age=calloc(n,sizeof(int));
    t->Z=malloc(n*sizeof(int));t->wt=calloc(ne,sizeof(int));
    if(!t->active||!t->where||!t->age||!t->Z||!t->wt){rc=-5;goto exit;}
    memcpy(t->Z,input,n*sizeof(int));
    for(int j=0;j<n;j++)if(input[j]>=0)update(t,j,input[j]);
    stats[0]=t->bad;
    for(int j=0;j<n;j++){
        int i=order[j];
        if(t->Z[i]<0){
           Move h={100000000,-1,-1,0};
           propose(t,i,-1,0,&h,mode);
           if(h.z<0){rc=-6;goto exit;}
           update(t,i,h.z);
        }
    }
    t->best=t->high=t->bad;stats[1]=t->bad;
    memcpy(out,t->Z,n*sizeof(int));
    double stop=clock()/(double)CLOCKS_PER_SEC+seconds;
    int last=0;
    for(t->step=1;t->step<=maxsteps&&t->bad;t->step++){
        if(t->step%2048==0&&clock()/(double)CLOCKS_PER_SEC>stop)break;
        int j=t->active[random32(g)%t->bad];
        Edge o=e[j];
        Move h={100000000,-1,-1,0};
        int u=mode;
        if(random32(g)%100<9)u^=1;
        propose(t,o.a,t->Z[o.b],o.d,&h,u);
        propose(t,o.b,t->Z[o.a],o.d,&h,u);
        if(h.x<0)continue;
        if(h.score>=0){
            if(t->wt[j]<512)t->wt[j]++;
            if(h.score>0 && (random32(g)&7))continue;
        }
        t->age[h.x]=t->step;update(t,h.x,h.z);
        if(t->bad<t->best){t->best=t->bad;last=t->step;}
        if(t->high>t->bad+t->bad/80){
            t->high=t->bad;memcpy(out,t->Z,n*sizeof(int));
        }
        if(t->bad>t->best*4+45||t->step-last>2800000)break;
    }
    if(t->bad<t->high){t->high=t->bad;memcpy(out,t->Z,n*sizeof(int));}
    stats[2]=t->best;stats[3]=t->step;stats[4]=last;stats[5]=t->bad;
    rc=t->high;
exit:
    free(t->Z);free(t->age);free(t->wt);free(t->where);free(t->active);
    release(g);return rc;
}
