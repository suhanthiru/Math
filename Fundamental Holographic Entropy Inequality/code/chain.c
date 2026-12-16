/* Exploratory repair of a nearly feasible doubled contraction.
   Reassign compact clusters. Retain an improvement only when exact checks
   on each changed edge confirm that no new violation appeared. */
#include "sparsebox.c"
#define CM 512
#define KEEP 18
typedef struct {
    Box b;
    int *z,*status,*work,*was,*a,*edge0;
    Edge *edges;
    int lim,call,maxcall,mode,best,goal,nactive,flips;
    int root,done,cap;
    double stop;
    long long calls;
} Patch;
static int patch(Patch*s,int n,int pos){
    if(n==pos){s->done=n;return 1;}
    if(++s->call>s->maxcall)return 0;
    Box*g=&s->b;
    int i=pos,weight=-9999;
    for(int j=pos;j<n;j++){
        int x=s->work[j],sc=(g->C[x]<=g->K?6:0);
        if(g->C[x]==1)return 0;
        for(int k=g->offset[x];k<g->offset[x+1];k++){
            Neighbor t=g->nb[k];
            if(s->status[t.x]==2)sc+=10-t.d;
        }
        if(sc>weight){i=j;weight=sc;}
    }
    int x=s->work[i];s->work[i]=s->work[pos];s->work[pos]=x;
    int pick=-1,d=10;
    int a=g->offset[x],b=g->offset[x+1];
    for(int k=a;k<b;k++){
        Neighbor t=g->nb[k];
        if(s->status[t.x]==2&&t.d<d){pick=t.x;d=t.d;}
    }
    if(pick<0)abort();
    int old=s->z[x],len=g->C[x],*D=domain(g,x);
    if(len>g->K){
        D=g->possible;
        if(d<=2)len=ball(g,&s->z[pick],1,d);
        else if(s->mode&1)len=ball(g,&old,1,2);
        else if(g->C[x]<5000)len=pins(g,x,D,g->m);
        else len=ball(g,&s->z[pick],1,d>4?4:d);
    }
    int q=0;int best[KEEP],opt[KEEP];
    for(int t=0;t<len;t++){
        int z=D[t];
        if(z==old||dist(g,z,s->z[pick])>d||!can(g,x,z))continue;
        int cnt=0,ok=1,sc=0;
        for(int k=a;k<b;k++){
            Neighbor v=g->nb[k];
            int y=v.x,st=s->status[y],dif=dist(g,z,s->z[y])-v.d;
            if(dif>0){
                if(st==2){ok=0;break;}
                if(st==1){sc+=3;continue;}
                if(s->edge0[v.e])continue;
                if(g->C[y]==1||n+(++cnt)>s->lim){ok=0;break;}
                sc+=80+4*dif;
            }else{
                if(s->edge0[v.e])sc-=18;
                if(dif<0)sc-=3;
            }
        }
        if(!ok)continue;
        sc+=dist(g,z,old)*4+(random32(g)%13);
        int j=q;
        while(j&&best[j-1]>sc){
            if(j<KEEP){best[j]=best[j-1];opt[j]=opt[j-1];}
            j--;
        }
        if(j<KEEP){opt[j]=z;best[j]=sc;if(q<KEEP)q++;}
    }
    s->status[x]=2;
    for(int j=0;j<q&&s->call<=s->maxcall;j++){
        int z=opt[j],t=n;
        for(int k=a;k<b;k++){
            Neighbor v=g->nb[k];int y=v.x;
            if(!s->status[y]&&!s->edge0[v.e]&&dist(g,z,s->z[y])>v.d){
                s->status[y]=1;s->work[t++]=y;
            }
        }
        s->z[x]=z;s->was[pos]=old;
        if(patch(s,t,pos+1))return 1;
        for(int k=n;k<t;k++)s->status[s->work[k]]=0;
        s->z[x]=old;
    }
    s->status[x]=1;
    /* Keep the pending set partition stable on rollback. */
    s->work[pos]=s->work[i];s->work[i]=x;
    return 0;
}
static inline double elapsed(void){return (double)clock()/CLOCKS_PER_SEC;}
API int repair(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*Z,int seed,int mode,int mx,int effort,int duration,int*stats){
    Patch S={0};Patch*s=&S;Box*g=&s->b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    s->stop=elapsed()+duration;
    g->seed=seed+8953; s->z=Z;s->edges=e;
    s->status=calloc(n,sizeof(int));s->was=calloc(CM,sizeof(int));s->work=calloc(CM,sizeof(int));s->edge0=calloc(ne,sizeof(int));
    if(!s->status||!s->was||!s->work||!s->edge0){rc=-3;goto out;}
    int B=0;
    for(int j=0;j<ne;j++)if(dist(g,Z[e[j].a],Z[e[j].b])>e[j].d){s->edge0[j]=1;B++;}
    s->a=malloc((B+1)*sizeof(int));
    if(!s->a){rc=-4;goto out;}
    B=0;
    for(int j=0;j<ne;j++)if(s->edge0[j])s->a[B++]=j;
    stats[0]=B;
    fprintf(stderr,"original bad %d at %.2f\n",B,elapsed());fflush(stderr);
    for(int r=2;r<=mx&&B&&r<CM;r+=r<8?1:r/2){
        s->lim=r;s->mode=mode;
        s->maxcall=(r<=4?20:r<=10?100:effort);
        int og=B;
        for(int j=B-1;j>0;j--){int k=random32(g)%(j+1),v=s->a[j];s->a[j]=s->a[k];s->a[k]=v;}
        for(int j=0;j<B;j++){
            if(elapsed()>=s->stop)break;
            int b=s->a[j];
            if(!s->edge0[b])continue;
            int flip=random32(g)&1;
            for(int side=0;side<2;side++){
                int x=(side^flip)?e[b].a:e[b].b;
                int y=(side^flip)?e[b].b:e[b].a;
                s->work[0]=y;s->status[y]=2;
                s->work[1]=x;s->status[x]=1;
                s->done=2;s->goal=b;s->call=0;
                int found=patch(s,2,1);s->calls+=s->call;
                for(int h=0;h<s->done;h++)s->status[s->work[h]]=0;
                if(found){
                    s->flips+=s->done-1;
                    for(int h=1;h<s->done;h++){
                        int v=s->work[h];
                        for(int k=g->offset[v];k<g->offset[v+1];k++){
                            Neighbor t=g->nb[k];
                            int w=dist(g,Z[v],Z[t.x])>t.d;
                            if(w&&!s->edge0[t.e])abort();
                            s->edge0[t.e]=w;
                        }
                    }
                    if(s->edge0[b])abort();
                    break;
                }
            }
        }
        B=0;
        for(int i=0;i<og;i++)if(s->edge0[s->a[i]])s->a[B++]=s->a[i];
        fprintf(stderr,"bound %d left %d (improved %d) changes %d calls %lld %.2f\n",r,B,og-B,s->flips,s->calls,elapsed());fflush(stderr);
        if(elapsed()>=s->stop)break;
    }
    stats[1]=s->flips;stats[2]=s->calls;
    rc=B;
out:
    free(s->work);free(s->status);free(s->edge0);free(s->a);free(s->was);
    release(g);return rc;
}
