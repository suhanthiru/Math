#include "hugewave.c"
API int propagate_only(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*Z,int cap,int effort,int*stats){
    Huge H={0};Huge*h=&H;Search*s=&h->s;Box*g=&s->b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->cap=cap;g->seed=98111;h->effort=effort;
    for(int i=0;i<n;i++){
        if(C[i]==1)s->single++;
        if(C[i]<=cap)push(g,i);
    }
    s->limit=n*12;
    s->history=malloc((size_t)(s->limit+1)*sizeof(Undo));
    if(!s->history){rc=-4;goto exit;}
    rc=spreadall(h,0);
    if(rc)goto exit;
    for(int x=0;x<n;x++)if(C[x]<=K){
        int*L=domain(g,x),d=200,b=-1;
        for(int j=0;j<C[x];j++){
            int r=dist(g,Z[x],L[j]);
            if(r<d){d=r;b=L[j];}
        }
        if(d){Z[x]=b;stats[0]++;stats[1]+=C[x]==1;}
        stats[2]++;
    }
    stats[3]=s->single;
exit:
    free(s->history);release(g);return rc;
}
