/* Independent integer checker for the sparse core certificates.
 * No LP, spanning tree oracle, parity basis, or vertex enumerator used.
 * Usage: check_pack n k graphs.g6 points.txt walks.pack
 * Input order and mask conventions in notes/sparse.md.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
#define V 20
#define E 30
#define P 65521
typedef uint32_t bits;
typedef uint64_t count;
#define BIT(i) (UINT32_C(1)<<(i))
#define REQUIRE(test) do{if(!(test)){fprintf(stderr,"check_pack:%d, graph %d row %d: %s\n",__LINE__,gid,point,#test);exit(1);}}while(0)
static int n,m,k,point,gid=-1;
static int u[E],v[E],x[E],d;
static bits star[V],cuts[1<<(V-1)],cuttable[1<<(V-1)];
static int cutcount;
static count heavy,three,terms,totalweights,maxweight,forced,doubled;
static count peakload,peakden=1;
static int peaki=-1,pure;
static int maxd,maxterms;
static FILE *walks;
static int large=0;

static count number(void){
    /* Unsigned decimal with mandatory whitespace or EOF separator */
    int c;
    do{c=getc(walks);}while(c==32||c==9||c==10||c==13);
    REQUIRE(c>='0'&&c<='9');
    count a=0;
    do{
        REQUIRE(a<=1000000000);
        a=10*a+(c-'0');
        c=getc(walks);
    }while(c>='0'&&c<='9');
    REQUIRE(a<=UINT64_C(10000000000)&&(c==EOF||c==32||c==9||c==10||c==13));
    return a;
}
static int done(FILE *f){
    int c;
    while((c=fgetc(f))!=EOF)if(c!=10&&c!=13&&c!=9&&c!=32)return 0;
    return feof(f)&&!ferror(f);
}
static int gcd(int a,int b){return b?gcd(b,a%b):a;}
static int pop(bits a){return __builtin_popcount(a);}
static int low(bits a){return __builtin_ctz(a);}

static void graph(char *line){
    REQUIRE(line[0]-63==n);
    int len=(int)strcspn(line,"\r\n"),idx=0,edge=0;
    REQUIRE(len==1+(n*(n-1)/2+5)/6);
    memset(star,0,sizeof(star));
    int i=0,j=1;
    for(int l=1;l<len;l++){
        int code=line[l]-63;
        REQUIRE(code>=0&&code<64);
        for(int b=32;b;b/=2){
            if(code&b){
                REQUIRE(j<n&&edge<m);
                u[edge]=i;v[edge]=j;
                star[i]|=BIT(edge);star[j]|=BIT(edge);edge++;
            }
            if(++i==j){j++;i=0;}
            idx++;
        }
    }
    REQUIRE(edge==m&&idx>=n*(n-1)/2);
    for(i=0;i<n;i++)REQUIRE(pop(star[i])>=3);
    /* Compute every cut, discarding only those certified by the deficit
       bound and the peeling proof. Include the k+2 case for tight rank. */
    cutcount=0;
    for(bits S=1;S<BIT(n-1);S++){
        bits b=cuttable[S]=cuttable[S&(S-1)]^star[low(S)];
        if(pop(b)>k+2)continue;
        for(i=0;i<n;i++)if(pop(star[i]&~b)<2)break;
        if(i==n)cuts[cutcount++]=b;
    }
}
static int inv[P],rank,row[E][E],used[E];
static void add_row(bits mask){
    if(rank==m)return;
    int a[E]={0};
    for(bits s=mask;s;s&=s-1)a[low(s)]=1;
    for(int i=0;i<m;i++)if(a[i]){
        if(!used[i]){
            unsigned r=inv[a[i]];
            for(int j=i;j<m;j++)row[i][j]=(unsigned)a[j]*r%P;
            used[i]=1;rank++;return;
        }
        unsigned r=(unsigned)(P-a[i]);
        for(int j=i+1;j<m;j++)a[j]=((unsigned)a[j]+r*(unsigned)row[i][j])%P;
    }
}
static bits verify_point(void){
    REQUIRE(d>1&&d<=1000);
    int deg[V]={0},g=d;
    bits units=0;
    rank=0;
    memset(used,0,sizeof(used));
    if(d>maxd)maxd=d;
    for(int e=0;e<m;e++){
        REQUIRE(1<=x[e]&&x[e]<=d);
        deg[u[e]]+=x[e];deg[v[e]]+=x[e];g=gcd(g,x[e]);
        if(x[e]==d){units+=BIT(e);add_row(BIT(e));}
    }
    REQUIRE(g==1);
    for(int i=0;i<n;i++){REQUIRE(deg[i]==2*d);add_row(star[i]);}
    int has3=0;
    for(int j=0;j<cutcount;j++){
        bits b=cuts[j];
        int total=0;
        for(bits s=b;s;s&=s-1)total+=x[low(s)];
        REQUIRE(total>=2*d);
        if(total==2*d)add_row(b);
        if(total==3*d&&!(b&~units))has3=1;
    }
    three+=has3;
    pure=has3;
    REQUIRE(rank==m);
    return units;
}

static void certificate(bits units){
    count t=number(),sum=0,load[E]={0};
    REQUIRE(t>=1&&t<=E+1);
    int double_used=0,attained=0;
    terms+=t;if((int)t>maxterms)maxterms=(int)t;
    for(count l=0;l<t;l++){
        count w=number(),f=number(),j=number();
        REQUIRE(w>=1&&f<BIT(m)&&j<BIT(m)&&!(j&(units|f)));
        if(j){double_used=1;doubled++;}
        sum+=w;
        /* Direct reconstruction of multiplicities, parity and components */
        bits odd=0,component[V];
        for(int a=0;a<n;a++)component[a]=BIT(a);
        for(bits s=(bits)(units|f|j);s;s&=s-1){
            int e=low(s),a=u[e],b=v[e];
            count mult=2-((f>>e)&1);
            load[e]+=mult*w;
            if(mult==1)odd^=BIT(a)|BIT(b);
            while(a!=low(component[a]))a=low(component[a]);
            while(b!=low(component[b]))b=low(component[b]);
            if(a!=b){
                int lo=a<b?a:b,hi=a^b^lo;
                component[lo]|=component[hi];component[hi]=BIT(lo);
            }
        }
        REQUIRE(!odd&&component[0]==BIT(n)-1);
    }
    heavy+=double_used;
    for(int e=0;e<m;e++){
        REQUIRE(3*d*load[e]<=4*x[e]*sum);
        if(3*d*load[e]==4*x[e]*sum)attained=1;
        if(!pure){
            count a=d*load[e],c=x[e]*sum;
            if((__uint128_t)a*peakden>(__uint128_t)c*peakload){
                peakload=a;peakden=c;peaki=point;
            }
        }
    }
    REQUIRE(!pure||attained);
    forced+=attained;totalweights+=sum;if(sum>maxweight)maxweight=sum;
    if(sum>=100000)large++;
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
        certificate(U);
        point++;
    }
    REQUIRE(feof(X)&&!ferror(X)&&done(walks)&&point>0);
    fclose(X);fclose(G);fclose(walks);
    count r=peakload,h=peakden;
    while(h){count t=r%h;r=h;h=t;}
    printf("NO_THREE n=%d k=%d load=%"PRIu64"/%"PRIu64" at=%d\n",
        n,k,peakload/r,peakden/r,peaki);
    printf("OK n=%d k=%d points=%d denom<=%d three-unit=%"PRIu64" extra-double=%"PRIu64" terms=%"PRIu64" maxterms=%d maxmass=%"PRIu64" saturated=%"PRIu64" seconds=%.2f\n",
      n,k,point,maxd,three,heavy,terms,maxterms,maxweight,forced,(double)(clock()-started)/CLOCKS_PER_SEC);
    return 0;
}
