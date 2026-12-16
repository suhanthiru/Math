/* Queue-ordered arc-consistency trace for extracting sparse LP candidates. */
#include "gridsolve.c"
EXPORT int tracegrid(int n,int m,int ne,edge *E,int *C,word *D,word *B,int *order,
                    int cap,int limit,int *trace,int *stats){
    ctx box={0},*g=&box;
    g->n=n;g->m=m;g->ne=ne;g->E=E;g->C=C;g->D=D;g->B=B;g->w=(m+63)/64;
    int w=g->w;
    int rc=init(g);if(rc)return rc;
    g->in=calloc(n,sizeof(int));g->queue=malloc(n*sizeof(int));
    if(!g->in||!g->queue)return -6;
    word *buf=malloc(16*w*sizeof(word));
    word *next=malloc(w*sizeof(word));
    int size=0;
    for(int i=0;i<n;i++)if(C[order[i]]<=cap)enqueue(g,order[i]);
    while(g->st<g->en){
        int x=g->queue[g->st++%g->n];
        g->in[x]=0;
        word *p=dom(g,x);
        int z=first(p,w);if(z<0){rc=-9;break;}
        int ready[16]={0};
        for(int i=g->offset[x];i<g->offset[x+1];i++){
            nb h=g->N[i];int y=h.y,d=h.d;
            if(g->C[x]>1&&g->C[y]==1)continue;
            word *q=dom(g,y),*b;
            if(g->C[x]==1)b=ball(g,z,d);
            else{
                b=buf+d*w;
                if(!ready[d]){
                    ready[d]=1;
                    memcpy(b,ball(g,z,d),w*sizeof(word));
                    for(int j=z/64;j<w;j++){
                        word r=p[j];if(j==z/64)r&=r-1;
                        while(r){
                            int k=64*j+__builtin_ctzll(r);r&=r-1;
                            word *v=ball(g,k,d);
                            for(int t=0;t<w;t++)b[t]|=v[t];
                        }
                    }
                }
            }
            int c=0;
            for(int j=0;j<w;j++){next[j]=q[j]&b[j];c+=__builtin_popcountll(next[j]);}
            if(c==g->C[y])continue;
            g->C[y]=c;
            if(size==limit){rc=-7;break;}
            trace[2*size]=y;trace[2*size+1]=x;size++;
            if(!c){rc=y+1;break;}
            memcpy(q,next,w*sizeof(word));
            if(c<=cap)enqueue(g,y);
        }
        if(rc)break;
    }
    stats[0]=size;stats[1]=g->en;
    free(next);free(buf);free(g->queue);free(g->in);free(g->N);free(g->offset);
    return rc;
}
