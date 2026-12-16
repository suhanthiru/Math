/* Check all unit marks. Include the graph parser and exact point witness
 * routines used by the independent verifier for the closed calculation. */
#define main unused_closed_check_main
#include "check_pack.c"
#undef main

static count hits,marked,distinct,distributions,common;

static void marked_point(bits U){
#ifdef TRIPOD
    if(!pure)return;
    bits pending[1<<10];int missing=0;
    for(int i=0;i<cutcount;i++)if(pop(cuts[i])==3&&!(cuts[i]&~U)){
        REQUIRE(missing<1024);pending[missing++]=cuts[i];
    }
    REQUIRE(missing>0);hits+=missing;
    distinct++;
    count dist=0;
    for(;;){
        count raw=number();
        if(!raw)break;
        count t=number(),sum=0,load[E]={0};
        REQUIRE(raw<BIT(m)&&!(raw&~U)&&t>0&&t<=(count)(m+n/2));
#else
    if(!U)return;
    distinct++;
    hits+=pop(U);
    bits todo=U;
    count dist=0;
    while(todo){
        count raw=number(),t=number(),sum=0,load[E]={0};
        REQUIRE(raw<BIT(m)&&!(raw&~U)&&(raw&todo)&&t>0&&t<=(count)(m+n/2));
#endif
        bits Q=(bits)raw;
        marked+=pop(Q);distributions++;dist++;
        for(count l=0;l<t;l++){
            count w=number(),f=number(),j=number();
            REQUIRE(w>0&&f<BIT(m)&&j<BIT(m)&&!(j&(f|U)));
            sum+=w;
            bits odd=0,used=(bits)(f|j|U);
            for(bits s=used;s;s&=s-1){
                int e=low(s);
                load[e]+=w*(2-((f>>e)&1));
                if(f&BIT(e))odd^=BIT(u[e])|BIT(v[e]);
            }
            REQUIRE(!odd);
            for(bits q=Q;q;q&=q-1){
                /* Delete all copies of one chosen mark, check the remaining
                 * support by merging pairwise component bitsets. */
                bits component[V];int nr=n;
                for(int h=0;h<n;h++)component[h]=BIT(h);
                for(bits s=used^BIT(low(q));s;s&=s-1){
                    int e=low(s);
                    bits a=component[u[e]],b=component[v[e]];
                    if(a==b)continue;
                    for(bits h=a|b;h;h&=h-1)component[low(h)]=a|b;
                    if(--nr==1)break;
                }
                REQUIRE(nr==1);
            }
        }
        for(int e=0;e<m;e++){
            REQUIRE(3*d*load[e]<=4*x[e]*sum);
            if(Q&BIT(e))REQUIRE(3*load[e]==4*sum);
#ifdef BALANCE_ALL
            if(U&BIT(e))REQUIRE(3*load[e]==4*sum);
#endif
        }
        terms+=t;
        if(t>(count)maxterms)maxterms=(int)t;
        if(sum>maxweight)maxweight=sum;
#ifdef TRIPOD
        int remain=0;
        for(int i=0;i<missing;i++)if(pending[i]&~Q)pending[remain++]=pending[i];
        missing=remain;
#else
        todo&=~Q;
#endif
    }
#ifdef TRIPOD
    REQUIRE(!missing);
#endif
    common+=dist==1;
}
int main(int argc,char **argv){
    REQUIRE(argc==6);
    n=atoi(argv[1]);k=atoi(argv[2]);m=n+k;
    REQUIRE(n>=6&&n<=V&&k>=3&&k<=10&&m<=E);
    inv[1]=1;
    for(int i=2;i<P;i++){
        inv[i]=P-(unsigned)(P/i)*inv[P%i]%P;
        REQUIRE((unsigned)i*inv[i]%P==1);
    }
    FILE *G=fopen(argv[3],"rb"),*X=fopen(argv[4],"rb");
    walks=!strcmp(argv[5],"-")?stdin:fopen(argv[5],"rb");
    REQUIRE(G&&X&&walks);
    int id=-1;
    char line[128];clock_t started=clock();
    for(;;){
        int q=fscanf(X,"%d",&id);
        if(q==EOF)break;
        REQUIRE(q==1&&id>=0&&id>=gid&&fscanf(X,"%d",&d)==1);
        if(id>gid){
            do{REQUIRE(fgets(line,sizeof(line),G));gid++;}while(gid<id);
            graph(line);
        }
        for(int e=0;e<m;e++)REQUIRE(fscanf(X,"%d",x+e)==1);
        bits U=verify_point();
        marked_point(U);point++;
    }
    REQUIRE(feof(X)&&!ferror(X)&&done(walks)&&point>0);
    fclose(X);fclose(G);fclose(walks);
    printf(
#ifdef TRIPOD
           "THREE_OK n=%d k=%d all=%d nonempty=%"PRIu64" cuts=%"PRIu64" one=%"PRIu64" dist=%"PRIu64" terms=%"PRIu64" maxterms=%d maxmass=%"PRIu64" seconds=%.2f\n",
#else
           "MARK_OK n=%d k=%d all=%d nonempty=%"PRIu64" marks=%"PRIu64" one=%"PRIu64" dist=%"PRIu64" terms=%"PRIu64" maxterms=%d maxmass=%"PRIu64" seconds=%.2f\n",
#endif
           n,k,point,distinct,hits,common,distributions,terms,maxterms,maxweight,(double)(clock()-started)/CLOCKS_PER_SEC);
    return 0;
}
