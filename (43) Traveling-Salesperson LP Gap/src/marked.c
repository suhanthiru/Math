/* Additional certificate generator for Wang's marked test.
 * The checker reads each entry independently of this simplex code.
 * A record can discharge several marks at once. */
#define main unused_closed_main
#include "pack.c"
#undef main
#define DMAX (M+N/2)
static mask Q,balanced;
static int dim,extra_at[M];
static double A[DMAX][DMAX+1],pi[DMAX];
static walk basis[DMAX];
static i64 W[DMAX];
static i64 steps,slow,joint,individual,need,terms,tagcount,unserved;
static int live[DMAX];
static mask ok[SZ];static int enough;
#ifdef FAST_BALANCE
/* Maximize total column mass plus the loads on all units beyond one.
 * The constraints bound these by 3d and d per unit, respectively.
 * The verifier is unchanged. */
#ifndef BALANCE_ALL
#error "FAST_BALANCE requires BALANCE_ALL"
#endif
static mask bridge[SZ];
static void find_bridges(void){
    for(int i=0;i<nconn;i++){
        mask f=connected[i],bad=0;
        for(mask t=unit&~f;t;t&=t-1)
            if(!spans((f|unit)^bit(first(t))))bad|=bit(first(t));
        bridge[i]=bad;
    }
}
#endif
static int tested;
static inline int legal(mask f,mask j){
#ifdef TRIPOD
    if(pop(Q&~f)!=1)return 0;
#endif
    mask s=f|unit|j;
    if(!spans(s))return 0;
    for(mask z=Q&~f;z;z&=z-1)if(!spans(s^bit(first(z))))return 0;
    return 1;
}
static int rational(void){
    i64 L=1;
    for(int i=0;i<dim;i++)if(live[i]&&A[i][dim]>EPS){
        double x=A[i][dim]*L;
        if(fabs(x-round(x))<1e-5)continue;
        i64 j;
        for(j=2;j<100000;j++)
            if(fabs(x*j-round(x*j))<1e-5)break;
        if(j==100000||L*j>100000000)return 0;
        L*=j;
    }
    i64 total=0,g=0,load[DMAX]={0};
    for(int i=0;i<dim;i++){
        W[i]=0;
        if(!live[i]||A[i][dim]<EPS)continue;
        if(A[i][dim]>1e6)return 0;
        i64 w=llround(A[i][dim]*L);
        if(w<=0||w>10000000000LL)return 0;
        W[i]=w;total+=w;g=gcd(g,w);
        mask f=basis[i].f,j=basis[i].j;
        ENSURE(!(f&j)&&!(unit&j)&&legal(f,j));
        for(mask s=f^unit;s;s&=s-1)load[first(s)]+=w;
#ifndef FAST_BALANCE
        for(mask s=f&balanced;s;s&=s-1)load[extra_at[first(s)]]+=w;
#endif
        for(mask s=j;s;s&=s-1)load[first(s)]+=2*w;
    }
    if(!total)return 0;
    for(int e=0;e<m;e++)
        if(3*d*load[e]>total*(x[e]==d?d:4*x[e]))return 0;
#ifdef FAST_BALANCE
    for(mask s=unit;s;s&=s-1)if(3*load[first(s)]!=total)return 0;
#else
    for(int e=m;e<dim;e++)if(3*load[e]!=2*total)return 0;
#endif
    for(int i=0;i<dim;i++)W[i]/=g;
    return 1;
}
static void prepare(mask marks,int attempt){
    Q=marks;dim=m;
#ifdef BALANCE_ALL
    balanced=unit;
#else
    balanced=Q;
#endif
#ifdef FAST_BALANCE
    dim++;
#else
    for(mask q=balanced;q;q&=q-1)extra_at[first(q)]=dim++;
#endif
    ENSURE(dim<=DMAX);
    if(attempt<2){
        enough=0;
#ifdef FAST_BALANCE
        for(int i=0;i<nconn;i++)if(!(bridge[i]&Q))ok[enough++]=connected[i];
#else
        for(int i=0;i<nconn;i++)if(legal(connected[i],0))ok[enough++]=connected[i];
#endif
    }else{
        for(int i=enough-1;i>0;i--){
            int j=random32()%(i+1);mask y=ok[i];ok[i]=ok[j];ok[j]=y;
        }
    }
}
static double enter_column(walk *z,int thorough){
    /* Impact of a marked edge is pi[e] for even, pi[extra] for odd. */
    double base=0;
    for(int e=0;e<m;e++)price[e]=pi[e];
#ifdef FAST_BALANCE
    base=pi[m];
    for(mask s=unit;s;s&=s-1)price[first(s)]-=1;
#else
    for(mask s=balanced;s;s&=s-1){
        int i=first(s);
        base+=pi[extra_at[i]];price[i]-=pi[extra_at[i]];
    }
#endif
    price_table();
    double best=1-EPS-base;
    for(int i=0;i<enough;i++){
        double q=cost(ok[i]^unit);
        if(q<best){best=q;z->f=ok[i];z->j=0;}
    }
    if(!thorough||best+base<0.95)return best+base;
#ifdef TRIPOD
    ENSURE(pop(Q)==3);
#else
    ENSURE(pop(Q)==1);
#endif
    slow++;
    int perm[M];
    for(int i=0;i<m;i++){
        int j=i;
        while(j&&pi[perm[j-1]]>pi[i]){perm[j]=perm[j-1];j--;}
        perm[j]=i;
    }
    for(int i=0;i<nc;i++){
        mask f=parity[i];
        mask exclude=Q&~f;
#ifdef TRIPOD
        if(pop(exclude)!=1)continue;
#endif
        double q=cost(f^unit);
        if(q>=best)continue;
        for(int v=0;v<n;v++)parent[v]=v;
        int k=n-1;
        for(mask s=(f|unit)&~exclude;s;s&=s-1)k-=join(first(s));
        mask j=0;
        for(int r=0;k&&r<m&&q<best;r++){
            int e=perm[r];
            if((exclude&bit(e))||!join(e))continue;
            j|=bit(e);k--;q+=2*pi[e];
        }
        if(q<best&&!k){best=q;z->f=f;z->j=j;}
    }
    return best+base;
}
static int fit(mask marks,int attempt){
    prepare(marks,attempt);
    memset(A,0,sizeof(A));memset(live,0,sizeof(live));
    double val0=0;
    for(int i=0;i<dim;i++){
        pi[i]=0;A[i][i]=1;
        A[i][dim]=i>=m?2*d:(x[i]==d?d:4*x[i]);
    }
#ifdef FAST_BALANCE
    A[m][dim]=3*d;
    double target=(3+pop(unit))*d;
#else
    double target=3*d;
#endif
    for(int iter=0;iter<350;iter++){
        steps++;
        if(val0>target-1e-7&&rational())return 1;
        walk z={0,0};int slack=-1;
        double delta=1-enter_column(&z,attempt>0);
        for(int j=0;j<dim;j++)if(-pi[j]>delta+EPS){slack=j;delta=-pi[j];}
        if(delta<=1.1*EPS)return 0;
        double dir[DMAX];int p=-1;
        double limit=1e50,largest=0;
        int col[2*DMAX],cnt=0;
        if(slack>=0)col[cnt++]=slack;
        else{
            for(mask s=z.f^unit;s;s&=s-1)col[cnt++]=first(s);
#ifdef FAST_BALANCE
            col[cnt++]=m;
#else
            for(mask s=z.f&balanced;s;s&=s-1)col[cnt++]=extra_at[first(s)];
#endif
            for(mask s=z.j;s;s&=s-1){col[cnt++]=first(s);col[cnt++]=first(s);}
        }
        for(int i=0;i<dim;i++){
            double y=0;
            for(int j=0;j<cnt;j++)y+=A[i][col[j]];
            dir[i]=y;if(y<=EPS)continue;
            double r=A[i][dim]/y;
            if(r<limit-EPS||(r<=limit+EPS&&y>largest+EPS)){limit=r;p=i;largest=y;}
        }
        if(p<0)return 0;
        live[p]=(slack<0);basis[p]=z;
        double inv=1.0/dir[p];
        for(int j=0;j<=dim;j++)A[p][j]*=inv;
        for(int i=0;i<dim;i++)if(i!=p&&fabs(dir[i])>EPS)
            for(int j=0;j<=dim;j++)A[i][j]-=dir[i]*A[p][j];
        for(int j=0;j<dim;j++)pi[j]+=delta*A[p][j];
        val0+=delta*A[p][dim];
    }
    return 0;
}
static mask output(FILE *O){
    i64 twice[M]={0},total=0;int z=0;
    mask enoughmarks=unit;
    for(int i=0;i<dim;i++)if(W[i]){
        z++;total+=W[i];
        mask f=basis[i].f,edges=f|unit|basis[i].j;
        for(mask t=enoughmarks&~f;t;t&=t-1){
            int e=first(t);
            if(!spans(edges^bit(e)))enoughmarks&=~bit(e);
            twice[e]+=W[i];
        }
    }
    for(mask t=enoughmarks;t;t&=t-1)if(3*twice[first(t)]!=total)enoughmarks&=~bit(first(t));
    ENSURE((enoughmarks&Q)==Q);
    terms+=z;tagcount++;
    fprintf(O,"%u %d",enoughmarks,z);
    for(int i=0;i<dim;i++)if(W[i])fprintf(O," %"PRId64" %u %u",W[i],basis[i].f,basis[i].j);
    fputc('\n',O);
    return enoughmarks;
}
int main(int argc,char **argv){
    ENSURE(argc==6||argc==7);n=atoi(argv[1]);m=n+atoi(argv[2]);
    ENSURE(n>=6&&n<=N&&m>n&&m<=M&&m-n+1<=K);
    FILE *G=fopen(argv[3],"r"),*F=fopen(argv[4],"r"),*O=fopen(argv[5],"wb");ENSURE(G&&F&&O);
    char line[200];clock_t t0=clock();
    int id,limit=argc>6?atoi(argv[6]):1000000000;
    while(idx<limit&&fscanf(F,"%d %d",&id,&d)==2){
        ENSURE(id>=gid&&d>1&&d<=1000);
        while(gid<id){ENSURE(fgets(line,sizeof(line),G));gid++;}
        static int last=-1;
        if(last!=id){readg(line);last=id;}
        unit=0;
        for(int e=0;e<m;e++){
            ENSURE(fscanf(F,"%d",x+e)==1&&x[e]>0&&x[e]<=d);
            if(x[e]==d)unit|=bit(e);
        }
#ifdef TRIPOD
        if(unit && three_cut()){
            /* Exhaust all cuts of the graph obtained by contracting
             * fractional components. Each such cut is a set of units. */
            tested++;
            mask starset[N]={0},active[N]={0};
            for(mask r=unit;r;r&=r-1){
                int e=first(r);
                starset[find(a[e])]^=bit(e);starset[find(b[e])]^=bit(e);
            }
            int cnt=0;
            for(int v=0;v<n;v++)if(find(v)==v)active[cnt++]=starset[v];
            nconn=0;
            for(int i=0;i<nc;i++)if(spans(parity[i]|unit))connected[nconn++]=parity[i];
            seed=idx+0x6a09e66712345678ULL;
            mask cross=0,served=0;
            for(mask r=1;r<bit(cnt-1);r++){
                cross^=active[first(r)];
                if(pop(cross)!=3)continue;
                need++;
                if((cross&served)==cross)continue;
                int trial=0;
                while(trial<6&&!fit(cross,trial))trial++;
                if(trial==6){
                    if(unserved++<20)fprintf(stderr,"FAIL n=%d k=%d point=%d graph=%d triple=%u\n",n,m-n,idx,gid,cross);
                    fprintf(O,"%u 0\n",cross);continue;
                }
                if(!trial)joint++;
                /* Record one witness for the requested cut. Including its
                 * other removable edges cannot substitute for a single
                 * witness that handles all three at another cut. */
                served=output(O);
            }
            fprintf(O,"0\n");
        }
#else
        if(unit){
            need+=pop(unit);tested++;
            nconn=0;
            for(int i=0;i<nc;i++)if(spans(parity[i]|unit))connected[nconn++]=parity[i];
#ifdef FAST_BALANCE
            find_bridges();
#endif
            seed=idx+0x6a09e66712345678ULL;
            if(fit(unit,0)){output(O);joint++;}
            else{
                mask rest=unit;
                while(rest){
                    mask q=bit(first(rest));int trial=0;
                    while(trial<6&&!fit(q,trial))trial++;
                    if(trial==6){
                        if(unserved++<30)fprintf(stderr,"FAIL n=%d k=%d point=%d graph=%d mark=%d\n",n,m-n,idx,gid,first(q));
                        fprintf(O,"%u 0\n",q);rest^=q;continue;
                    }
                    individual++;rest&=~output(O);
                }
            }
        }
#endif
        idx++;
    }
    ENSURE(idx>0&&(idx==limit||feof(F))&&!ferror(F)&&!ferror(O));
    ENSURE(fclose(O)==0);fclose(G);fclose(F);
    printf(
#ifdef TRIPOD
           "THREE n=%d k=%d all=%d nonempty=%d cuts=%"PRId64" fast=%"PRId64" individual=%"PRId64" missed=%"PRId64" rows=%"PRId64" terms=%"PRId64" pivots=%"PRId64" slow=%"PRId64" seconds=%.2f\n",
#else
           "MARKED n=%d k=%d all=%d nonempty=%d marks=%"PRId64" one=%"PRId64" individual=%"PRId64" missed=%"PRId64" rows=%"PRId64" terms=%"PRId64" pivots=%"PRId64" slow=%"PRId64" seconds=%.2f\n",
#endif
          n,m-n,idx,tested,need,joint,individual,unserved,tagcount,terms,steps,slow,(double)(clock()-t0)/CLOCKS_PER_SEC);
    return unserved?3:0;
}
