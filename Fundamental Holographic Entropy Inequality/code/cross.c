/* Stitch compatible components from two close assignments. */
#include "sparsebox.c"
static inline double seconds(void){return (double)clock()/CLOCKS_PER_SEC;}
API int cross(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*Z,int q,int*M,int seed,int maxstep,int seconds_limit,int*stats){
    Box b={0};Box*g=&b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->seed=seed+441;
    int *bad=malloc(ne*sizeof(int)), *flag=calloc(ne,sizeof(int));
    int count=0;long long changes=0;
    if(!bad||!flag){rc=-2;goto end;}
    for(int i=0;i<ne;i++)if(dist(g,Z[e[i].a],Z[e[i].b])>e[i].d){bad[count++]=i;flag[i]=1;}
    double stop=seconds()+seconds_limit;
    for(int step=0;step<maxstep&&count&&seconds()<stop;step++){
        int id=step%q,*U=M+(size_t)n*id;
        int og=count,trans=0,sz=0,scans=0,most=0;
        for(int j=0;j<count;j++){
            int h=j+random32(g)%(count-j),t=bad[h];bad[h]=bad[j];bad[j]=t;
        }
        for(int j=0;j<count&&seconds()<stop;j++){
            int i=bad[j];if(!flag[i])continue;
            int flip=random32(g)&1;
            for(int side=0;side<2;side++){
                int x=(side^flip)?e[i].a:e[i].b;
                if(U[x]<0||U[x]==Z[x])continue;
                g->head=0;g->tail=1;g->queue[0]=x;g->used[x]=1;
                int ok=1;
                while(g->head<g->tail&&ok){
                    int v=g->queue[g->head++],a=U[v];
                    for(int k=g->offset[v];k<g->offset[v+1];k++){
                        Neighbor r=g->nb[k];int y=r.x;
                        if(flag[r.e]&&r.e!=i)continue;
                        int t=g->used[y]?U[y]:Z[y];
                        if(dist(g,a,t)<=r.d)continue;
                        if(g->used[y]||U[y]<0||dist(g,a,U[y])>r.d){ok=0;break;}
                        g->used[y]=1;g->queue[g->tail++]=y;
                    }
                }
                scans+=g->head;
                if(g->tail>most)most=g->tail;
                for(int r=0;r<g->tail;r++)g->used[g->queue[r]]=0;
                if(!ok)continue;
                trans++;sz+=g->tail;changes+=g->tail;
                for(int r=0;r<g->tail;r++){
                    int y=g->queue[r];Z[y]=U[y];
                }
                for(int r=0;r<g->tail;r++){
                    int v=g->queue[r];
                    for(int k=g->offset[v];k<g->offset[v+1];k++){
                        Neighbor h=g->nb[k];
                        int w=dist(g,Z[v],Z[h.x])>h.d;
                        if(w&&!flag[h.e])abort();
                        flag[h.e]=w;
                    }
                }
                if(flag[i])abort();
                break;
            }
        }
        count=0;
        for(int j=0;j<og;j++)if(flag[bad[j]])bad[count++]=bad[j];
        fprintf(stderr,"pass %d remaining %d patches %d edits %d scans %d max %d %.1f s\n",step,count,trans,sz,scans,most,seconds());
        fflush(stderr);
    }
    rc=count;
    stats[0]=changes;
end:
    free(bad);free(flag);release(g);return rc;
}
