/* Constraint propagation on the explicit part of a cached search. */
#include "bigimprove.c"
typedef struct {int x,a;} Undo;
typedef struct {
    Box b; int nt,limit;
    Undo *history;
    int *initial,*touched,*support;
    int single,stops,quiet;
} Search;
static void rewind_to(Search*s,int pos){
    Box*g=&s->b;
    while(g->head<g->tail)g->used[g->queue[g->head++%g->n]]=0;
    g->head=g->tail=0;
    while(s->nt>pos){
        Undo e=s->history[--s->nt];
        if(g->C[e.x]==1)s->single--;
        if(e.a==1)s->single++;
        g->C[e.x]=e.a;
    }
}
static inline void change(Search*s,int x,int z,int origin){
    Box*g=&s->b;
    if(s->nt>=s->limit)abort();
    s->history[s->nt++]=(Undo){x,g->C[x]};
    if(g->C[x]==1)s->single--;
    if(z==1)s->single++;
    g->C[x]=z;
    if(z && z<=g->cap)push(g,x);
    note(g,x,origin);
}
static int propagate(Search*s){
    Box*g=&s->b;
    while(g->head<g->tail){
        int x=g->queue[g->head++%g->n];g->used[x]=0;
        int n=g->C[x],*xs=domain(g,x);
        for(int j=g->offset[x];j<g->offset[x+1];j++){
            Neighbor nb=g->nb[j];
            int y=nb.x,m=g->C[y];
            if(m>g->K)continue;
            int *ys=domain(g,y);
            int z=m;
            for(int i=0;i<z;){
                int a=ys[i],k=0;
                while(k<n && dist(g,xs[k],a)>nb.d)k++;
                if(k<n){i++;continue;}
                ys[i]=ys[--z];ys[z]=a;
            }
            if(m!=z){
                change(s,y,z,x);
                if(!z)return y+1;
            }
        }
    }
    g->head=g->tail=0;
    return 0;
}
static int assume(Search*s,int x,int z,int yes){
    Box*g=&s->b;
    int n=g->C[x],*a=domain(g,x),i=0;
    while(i<n && a[i]!=z)i++;
    if(i>=n)return yes?x+1:0;
    int b=yes?0:n-1;
    a[i]=a[b];a[b]=z;
    change(s,x,yes?1:n-1,x);
    return (yes||n>=2)?propagate(s):x+1;
}
static void announce(Search*s,int x,int z,int yes,int rc,int mark){
    Box*g=&s->b;
    if(s->quiet)return;
    fprintf(stderr,"wave %d %d %c %d rc %d edits %d single %d sec %.2f\n",g->guesses,x,yes?'=':'!',z,rc,s->nt-mark,s->single,clock()/(double)CLOCKS_PER_SEC);
    fflush(stderr);
}
API int waves(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*order,int cap,int mode,int seed,int *Z,int *trace,int limit,int*stats,int maxtry,int *suggest,int scan){
    Search s={0};Box*g=&s.b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->seed=seed+1999;g->cap=cap;g->tmax=limit;g->trace=trace;
    for(int i=0;i<n;i++){
        if(C[i]<=K)s.limit+=C[i];
        if(C[i]<=cap)push(g,i);
    }
    s.history=malloc((size_t)(s.limit+1)*sizeof(Undo));
    if(!s.history){rc=-4;goto exit;}
    rc=propagate(&s);
    announce(&s,-1,-1,1,rc,0);
    if(rc)goto exit;
    int stuck=0;
    for(int it=0;it<n&&g->guesses<maxtry;it++){
        int x=order[it];
        if(C[x]<=1||C[x]>K)continue;
        if(scan && C[x]>scan)continue;
        int z=-1;
        if(suggest)for(int t=0;t<C[x];t++)if(domain(g,x)[t]==suggest[x])z=suggest[x];
        if(z<0)z=choice(g,x,mode);
        if(z<0){rc=x+1;break;}
        int mark=s.nt;
        g->guesses++;
        s.quiet=g->guesses>14;
        int choices=scan?C[x]:1;
        int *list=malloc(choices*sizeof(int));
        if(!list){rc=-5;goto exit;}
        if(scan)memcpy(list,domain(g,x),choices*sizeof(int));
        else list[0]=z;
        for(int r=0;r<choices;r++){
            z=list[r];mark=s.nt;
            int firstTrace=g->nt;
            rc=assume(&s,x,z,1);
            if(rc || s.nt-mark>60000)s.quiet=stuck>50;
            announce(&s,x,z,1,rc,mark);
            if(!rc&&!scan)break;
            rewind_to(&s,mark);
            if(rc){
                stuck++;
                rc=assume(&s,x,z,0);
                announce(&s,x,z,0,rc,mark);
                if(rc || C[x]==1)break;
            }else g->nt=firstTrace;
        }
        free(list);
        if(rc)break;
        if(!scan && C[x]>1)it--;
    }
    stats[0]=stuck;stats[1]=g->guesses;stats[2]=g->nt;stats[3]=s.nt;
    for(int i=0;i<n;i++)Z[i]=C[i]==1?domain(g,i)[0]:-1;
exit:
    free(s.history);release(g);return rc;
}
