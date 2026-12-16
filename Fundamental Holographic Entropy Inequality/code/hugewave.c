/* Reversible table search. If there is no way through a decision, leave
   it unresolved. No unsuccessful search is used for a negative claim. */
#include "testwave.c"
typedef struct {
    Search s;
    int *start,*mob,*order,*rank,*suggest;
    int skip,prune,mode,effort,reject,hint,stuck;
    long long probes;
} Huge;
static inline int filter(Box*g,int n,int *xs,int m,int *ys,int d){
    int z=m;
    for(int i=0;i<z;){
        int a=ys[i],k=0;
        while(k<n && dist(g,xs[k],a)>d)k++;
        if(k<n){i++;continue;}
        ys[i]=ys[--z];ys[z]=a;
    }
    return z;
}
static inline int pinned(Box*g,int x,int k,int *D){
    int m=0;
    for(int i=0;i<k;i++)if(can(g,x,D[i]))D[m++]=D[i];
    return m;
}
static int refine(Huge*h,int y,int x,int radius,int K){
    /* Reduce an implicit pin domain by short balls and already solved neighbors. */
    Box*g=&h->s.b;
    int best=-1,p=20,live=0;
    if(x>=0 && radius==2 && g->C[x]<=h->effort){best=x;p=2;}
    else{
        for(int j=g->offset[y];j<g->offset[y+1];j++){
            Neighbor a=g->nb[j];
            if(g->C[a.x]==1){
               live++;
               if(a.d<p){p=a.d;best=a.x;}
            }
        }
        if(K<=g->K && p>2 && live<4)return K+1;
    }
    int *D=g->possible,k;
    if(p<=2){
        k=ball(g,domain(g,best),g->C[best],p);
        k=pinned(g,y,k,D);
    }else{k=pins(g,y,D,g->m);best=-1;}
    for(int pass=0;pass<2;pass++){
        for(int j=g->offset[y];j<g->offset[y+1]&&k;j++){
            Neighbor a=g->nb[j];int q=a.x,n=g->C[q];
            if(q==best||!n||n>(pass?g->cap:1)||(pass&&n==1))continue;
            k=filter(g,n,domain(g,q),k,D,a.d);
        }
        if(k>K)return K+1;
    }
    if(k<=g->K && K==g->K)memcpy(domain(g,y),D,k*sizeof(int));
    return k;
}
static int spreadall(Huge*h,int tolerate){
    Search*s=&h->s;Box*g=&s->b;
    while(g->head<g->tail){
        int x=g->queue[g->head++%g->n];g->used[x]=0;
        int n=g->C[x],*xs=domain(g,x);
        if(!n)continue;
        h->probes++;
        if(!(h->probes%320000)) {
            fprintf(stderr,"wave %lld guesses %d single %d reject %d deferred %d sec %.1f\n",h->probes,g->guesses,s->single,h->reject,h->stuck,clock()/(double)CLOCKS_PER_SEC);
            fflush(stderr);
        }
        for(int j=g->offset[x];j<g->offset[x+1];j++){
            Neighbor nb=g->nb[j];int y=nb.x,m=g->C[y];
            if(!m)continue;
            int z;
            if(m>g->K){
                if(n>h->effort||(nb.d>2 && (n>1 || h->skip)))continue;
                z=refine(h,y,x,nb.d,g->K);
                if(z>g->K)continue;
            }else z=filter(g,n,xs,m,domain(g,y),nb.d);
            if(m!=z){
                change(s,y,z,x);
                if(!z){
                    if(!tolerate)return y+1;
                    h->stuck++;
                }
            }
        }
    }
    g->head=g->tail=0;
    return 0;
}
static int decide(Huge*h,int x,int a,int*D,int cnt,int*ignore){
    Box*g=&h->s.b;
    int best=-1,mode=h->mode;
    double sc0=-1e99;
    for(int j=0;j<a;j++){
        int z=D[j],ok=1;
        for(int k=0;k<cnt;k++)if(z==ignore[k]){ok=0;break;}
        if(!ok)continue;
        double sc=(random32(g)/4294967296.)*((mode&2)?0.33:0.0001);
        if(h->suggest && h->suggest[x]==z)sc+=h->hint/100.;
#ifdef FOLLOW
        if(h->suggest && h->suggest[x]>=0)sc-=dist(g,z,h->suggest[x])*0.33;
#endif
        for(int i=g->offset[x];i<g->offset[x+1];i++){
            Neighbor nb=g->nb[i];int y=nb.x,b=g->C[y];
#ifdef FOLLOW
            if(h->suggest && b!=1 && h->suggest[y]>=0 && dist(g,z,h->suggest[y])>nb.d)sc-=1.5;
#endif
            if(!b||b>g->K)continue;
            int k=0,*r=domain(g,y);
            for(int t=0;t<b;t++)k+=(dist(g,z,r[t])<=nb.d);
            if(!k){ok=0;break;}
            sc+=(mode&1)?log((double)k):(double)k/b;
        }
        if(mode&4)sc+=g->yoff[g->idx[z]+1]*0.003-g->yoff[g->idx[z]]*0.003;
        if(ok&&sc>sc0){best=z;sc0=sc;}
    }
    return best;
}
static int make(Huge*h,int x,int z,int tolerate){
    Search*s=&h->s;Box*g=&s->b;
    if(g->C[x]<=g->K){
        int i=0,*D=domain(g,x);
        while(i<g->C[x]&&D[i]!=z)i++;
        if(i==g->C[x])abort();
        D[i]=D[0];D[0]=z;
    }else domain(g,x)[0]=z;
    change(s,x,1,x);
    return spreadall(h,tolerate);
}
API int attempt(int n,int m,int K,int stride,W*A,unsigned char*dx,unsigned char*dy,
       int ne,Edge*e,int*C,int*D,Code*labels,int*idx,int*rev,int nall,int*yoff,int*ystep,
       int*order,int cap,int mode,int seed,int *Z,int *suggest,int hint,int effort,int skip,int*stats){
    Huge H={0};Huge*h=&H;Search*s=&h->s;Box*g=&s->b;
    int rc=setup(g,n,m,K,stride,A,dx,dy,ne,e,C,D,labels,idx,rev,nall,yoff,ystep);
    if(rc){release(g);return rc;}
    g->seed=seed+1999;g->cap=cap;
    h->suggest=suggest;h->hint=hint;h->mode=mode;h->effort=effort;h->skip=skip;
    for(int i=0;i<n;i++){
        if(C[i]==1)s->single++;
        if(C[i]<=cap)push(g,i);
    }
    s->limit=n*12;
    s->history=malloc((size_t)(s->limit+1)*sizeof(Undo));
    if(!s->history){rc=-4;goto exit;}
    rc=spreadall(h,0);
    if(rc)goto exit;
    fprintf(stderr,"initial %d single %d elapsed %.2f\n",s->nt,s->single,clock()/(double)CLOCKS_PER_SEC);
    fflush(stderr);
#ifdef RESORT
    /* Once all currently known arc consequences have propagated, rescan
       domain sizes. Keep the random order only within ties. */
    {
       int *counter=calloc(m+2,sizeof(int));
       if(!counter){rc=-7;goto exit;}
       for(int i=0;i<n;i++)counter[C[i]+1]++;
       for(int i=1;i<=m;i++)counter[i]+=counter[i-1];
       for(int i=0;i<n;i++){
           int x=order[i]; Z[counter[C[x]]++]=x;
       }
       memcpy(order,Z,n*sizeof(int)); free(counter);
    }
#endif
    for(int it=0;it<n;it++){
        int x=order[it];
        if(C[x]<=1)continue;
        int tries=0,ignore[20],first=-1,found=0;
        s->nt=0;
        if(C[x]>K){
            int z=refine(h,x,-1,0,K);
            if(z<=K){
               change(s,x,z,x);
               if(!z){h->stuck++;continue;}
               if(spreadall(h,0)){rewind_to(s,0);}
               else if(z==1)continue;
               s->nt=0;
            }
        }
        g->guesses++;
        for(;tries<13;tries++){
            int a=C[x],*L=domain(g,x);
            if(a>K){a=refine(h,x,-1,0,m);L=g->possible;}
            int z=decide(h,x,a,L,tries,ignore);
            if(z<0)break;
            if(first<0)first=z;
            int bad=make(h,x,z,0);
            if(g->guesses<=12){
                fprintf(stderr,"try %d %d = %d bad %d edits %d single %d elapsed %.1f\n",g->guesses,x,z,bad,s->nt,s->single,clock()/(double)CLOCKS_PER_SEC);
                fflush(stderr);
            }
            if(!bad){found=1;break;}
            rewind_to(s,0);ignore[tries]=z;h->reject++;
        }
        if(!found){
#ifdef DEFER_CONFLICTS
            C[x]=0;h->stuck++;
#else
            if(first>=0)make(h,x,first,1);
            else{C[x]=0;h->stuck++;}
#endif
        }
    }
    stats[0]=h->stuck;stats[1]=g->guesses;stats[2]=h->reject;stats[3]=s->single;
    for(int i=0;i<n;i++)Z[i]=C[i]==1?domain(g,i)[0]:-1;
exit:
    free(s->history);release(g);return rc;
}
