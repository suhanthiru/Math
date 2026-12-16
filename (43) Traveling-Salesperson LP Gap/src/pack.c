/* Find sparse, exact mandatory-unit certificates. The simplex is a heuristic.
 * Every emitted certificate passes a separate integer test in this program
 * and can be checked without solving anything (see check_pack.c).
 * Graph and weight formats as in dd.c. Input supported up to k=10, n<=20.
 */
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <math.h>
#include <string.h>
#include <time.h>
typedef uint32_t mask;
typedef int64_t i64;
#define K 11
#define M 31
#define N 22
#define SZ (1<<K)
#define EPS 1e-8
static int n,m,gid=-1,idx;
#define ENSURE(x) do{if(!(x)){fprintf(stderr,"pack:%d graph %d input %d: %s\n",__LINE__,gid,idx,#x);exit(2);}}while(0)
static inline mask bit(int e){return UINT32_C(1)<<e;}
static inline int first(mask x){return __builtin_ctz(x);}
static inline int pop(mask x){return __builtin_popcount(x);}
static i64 gcd(i64 a,i64 b){while(b){i64 v=a%b;a=b;b=v;}return a<0?-a:a;}

static int a[M],b[M],d,x[M];
static mask ports[N],unit;
static int nc;
static mask parity[SZ],connected[SZ];
static int nconn;
static i64 pivots,full_calls,fast_count,triples;
static int top=4,bot=3;
static unsigned long long seed;
static unsigned random32(void){
    seed=seed*6364136223846793005ULL+1442695040888963407ULL;
    return (unsigned)(seed>>32);
}
static void readg(const char *s){
    ENSURE(s[0]==63+n);
    int position=0,e=0;
    memset(ports,0,sizeof(ports));
    for(int j=0;j<n;j++)for(int i=0;i<j;i++,position++)
        if((s[1+position/6]-63)>>(5-position%6)&1){
            ENSURE(e<m);a[e]=i;b[e]=j;
            ports[i]|=bit(e);ports[j]|=bit(e);e++;
        }
    ENSURE(e==m);
    mask seen=1,tree=0,path[N]={0};
    for(int t=1;t<n;t++){
        int found=0;
        for(e=0;e<m;e++){
            int u=a[e],v=b[e];
            if((seen>>v)&1){int h=u;u=v;v=h;}
            if(((seen>>u)&1)&&!((seen>>v)&1)){
                seen|=bit(v);tree|=bit(e);path[v]=path[u]^bit(e);found=1;break;
            }
        }
        ENSURE(found);
    }
    nc=1;parity[0]=0;
    for(e=0;e<m;e++)if(!(tree&bit(e))){
        mask C=path[a[e]]^path[b[e]]^bit(e);
        ENSURE(nc*2<=SZ);
        for(int i=0;i<nc;i++)parity[i+nc]=parity[i]^C;
        nc*=2;
    }
}
static inline int spans(mask z){
    if(pop(z)<n-1)return 0;
    mask seen=1,todo=1;
    while(todo){
        int u=first(todo);todo&=todo-1;
        mask taken=ports[u]&z;
        z^=taken;
        for(mask w=taken;w;w&=w-1){
            int j=first(w),v=u^a[j]^b[j];
            if(!(seen&bit(v))){seen|=bit(v);todo|=bit(v);}
        }
    }
    return seen==bit(n)-1;
}
static int parent[N];
static inline int find(int i){
    while(parent[i]!=i){parent[i]=parent[parent[i]];i=parent[i];}
    return i;
}
static inline int join(int e){
    int u=find(a[e]),v=find(b[e]);if(u==v)return 0;parent[v]=u;return 1;
}
static int three_cut(void){
    for(int v=0;v<n;v++)parent[v]=v;
    for(mask h=(bit(m)-1)^unit;h;h&=h-1)join(first(h));
    mask stars[N]={0},active[N];
    int cnt=0;
    for(mask h=unit;h;h&=h-1){
        int e=first(h);
        stars[find(a[e])]^=bit(e);
        stars[find(b[e])]^=bit(e);
    }
    for(int v=0;v<n;v++)if(find(v)==v)active[cnt++]=stars[v];
    mask cross=0;
    for(mask h=1;h<bit(cnt-1);h++){
        cross^=active[first(h)];
        if(pop(cross)==3)return 1;
    }
    return 0;
}
typedef struct{mask f,j;} walk;
static double price[M],B[M][M+1],val;
static walk bas[M];
static int walk_at[M];
static double sums[4][256];
static inline double cost(mask f){
    return sums[0][f&255]+sums[1][(f>>8)&255]+sums[2][(f>>16)&255]+sums[3][f>>24];
}
static void price_table(void){
    for(int i=0;i<4;i++){
        if(m<=i*8){sums[i][0]=0;continue;}
        for(int j=0;j<8&&j+i*8<m;j++){
            double w=price[j+i*8];
            for(int k=0;k<(1<<j);k++)sums[i][(1<<j)+k]=sums[i][k]+w;
        }
    }
}

/* Minimize over all odd sets, completing disconnected ones by Kruskal. */
static double best_walk(walk *z,int thorough){
    double best=1-EPS;
    price_table();
    for(int i=0;i<nconn;i++){
        double q=cost(connected[i]^unit);
        if(q<best){best=q;z->f=connected[i];z->j=0;}
    }
    if(!thorough||best<0.95)return best;
    full_calls++;
    int perm[M];
    for(int i=0;i<m;i++){
        int j=i;
        while(j&&price[perm[j-1]]>price[i]){perm[j]=perm[j-1];j--;}
        perm[j]=i;
    }
    for(int i=0;i<nc;i++){
        mask f=parity[i];
        double q=cost(f^unit);
        if(q>=best)continue;
        for(int v=0;v<n;v++)parent[v]=v;
        int k=n-1;
        for(mask s=f|unit;s;s&=s-1)k-=join(first(s));
        mask j=0;
        for(int l=0;k&&l<m&&q<best;l++)if(join(perm[l])){
            j|=bit(perm[l]);k--;q+=2*price[perm[l]];
        }
        if(q<best&&!k){best=q;z->f=f;z->j=j;}
    }
    return best;
}

static i64 weights[M];
static int certify(void){
    /* Use a common small denominator for positive basis weights. Exact
       inequalities below are the decision, irrespective of rounding. */
    i64 L=1;
    for(int i=0;i<m;i++)if(walk_at[i]&&B[i][m]>EPS){
        double g=B[i][m]*L;
        if(fabs(g-round(g))<1e-5)continue;
        i64 j;
        for(j=2;j<100000;j++)
            if(fabs(g*j-round(g*j))<1e-5)break;
        if(j==100000||L*j>100000000)return 0;
        L*=j;
    }
    i64 sum=0,counts[M]={0};
    for(int i=0;i<m;i++){
        weights[i]=0;
        if(!walk_at[i]||B[i][m]<EPS)continue;
        if(B[i][m]>1e6)return 0;
        i64 w=llround(B[i][m]*L);
        if(w<=0||w>10000000000LL)return 0;
        weights[i]=w;sum+=w;
        mask f=bas[i].f,j=bas[i].j;
        ENSURE(!(f&j)&&!(unit&j)&&spans(f|unit|j));
        for(int v=0;v<n;v++)ENSURE(!(pop(f&ports[v])&1));
        for(mask h=f^unit;h;h&=h-1)counts[first(h)]+=w;
        for(mask h=j;h;h&=h-1)counts[first(h)]+=2*w;
    }
    if(!sum)return 0;
    for(int j=0;j<m;j++)if((i64)bot*d*counts[j]>sum*(d==x[j]?(top-bot)*d:top*x[j]))return 0;
    i64 g=0;
    for(int i=0;i<m;i++)g=gcd(g,weights[i]);
    for(int i=0;i<m;i++)weights[i]/=g;
    return 1;
}

static int solve(int attempt){
    const int thorough=attempt>0;
    memset(B,0,sizeof(B));
    memset(walk_at,0,sizeof(walk_at));
    val=0;
    for(int i=0;i<m;i++){
        price[i]=0;
        B[i][i]=1;
        B[i][m]=(x[i]==d?(top-bot)*d:top*x[i]);
    }
    if(attempt>=2){
        for(int i=nconn-1;i>0;i--){
            int j=random32()%(i+1);mask v=connected[i];connected[i]=connected[j];connected[j]=v;
        }
    }
    for(int iter=0;iter<300;iter++){
        pivots++;
        if(val>bot*d-1e-7 && certify())return 1;
        /* Dual multipliers of the current basis can be negative on
           slack columns. Include those as possible entering variables. */
        walk z={0,0};
        int slack=-1;
        double delta=1-best_walk(&z,thorough);
        for(int j=0;j<m;j++)if(-price[j]>delta+EPS){slack=j;delta=-price[j];}
        if(delta<=1.1*EPS)return 0;
        double dir[M]; int p=-1;
        double limit=1e50,largest=0;
        for(int i=0;i<m;i++){
            double y=0;
            if(slack>=0)y=B[i][slack];
            else{
                for(mask s=z.f^unit;s;s&=s-1)y+=B[i][first(s)];
                for(mask s=z.j;s;s&=s-1)y+=2*B[i][first(s)];
            }
            dir[i]=y;
            if(y<=EPS)continue;
            double ratio=B[i][m]/y;
            if(ratio<limit-EPS || (ratio<=limit+EPS && y>largest+EPS)){
                limit=ratio;p=i;largest=y;
            }
        }
        if(p<0)return 0;
        walk_at[p]=(slack<0);
        bas[p]=z;
        double inv=1.0/dir[p];
        for(int j=0;j<=m;j++)B[p][j]*=inv;
        for(int i=0;i<m;i++)if(i!=p&&fabs(dir[i])>EPS)
            for(int j=0;j<=m;j++)B[i][j]-=dir[i]*B[p][j];
        for(int j=0;j<m;j++)price[j]+=delta*B[p][j];
        val+=delta*B[p][m];
    }
    return 0;
}

int main(int argc,char **argv){
    ENSURE(argc==6||argc==8);
    int num0=argc==8?atoi(argv[6]):4,den0=argc==8?atoi(argv[7]):3,miss=0;
    ENSURE(den0>0&&num0>den0&&3*num0<=4*den0&&num0<=1000);
    n=atoi(argv[1]);m=n+atoi(argv[2]);
    ENSURE(n>=6&&n<=N&&m>n&&m<=M&&m-n+1<=K);
    FILE *G=fopen(argv[3],"r"),*F=fopen(argv[4],"r"),*O=fopen(argv[5],"wb");ENSURE(G&&F&&O);
    char line[200];clock_t t0=clock();
    int id,failed=0;long long nt=0;
    while(fscanf(F,"%d %d",&id,&d)==2){
        ENSURE(id>=gid&&d>1&&d<=1000);
        while(gid<id){ENSURE(fgets(line,sizeof(line),G));gid++;}
        static int last=-1;
        if(last!=id){readg(line);last=id;}
        unit=0;
        for(int e=0;e<m;e++){
            ENSURE(fscanf(F,"%d",x+e)==1&&x[e]>0&&x[e]<=d);
            if(x[e]==d)unit|=bit(e);
        }
        int three=(argc==8&&three_cut());
        triples+=three;
        top=three?4:num0;bot=three?3:den0;
        nconn=0;
        for(int i=0;i<nc;i++)if(spans(parity[i]|unit))connected[nconn++]=parity[i];
        seed=idx+0x6a09e66712345678ULL;
        int t=0;
        int limit=3*top<4*bot?2:5;
        while(t<limit&&!solve(t))t++;
        if(t==2&&limit==2){
            if(miss++<16)fprintf(stderr,"probe n=%d k=%d idx=%d graph=%d\n",n,m-n,idx,gid);
            top=4;bot=3;t=0;
            while(t<5&&!solve(t))t++;
        }
        if(t<5){
            fast_count+=!t;
            int num=0;
            for(int i=0;i<m;i++)num+=weights[i]>0;
            nt+=num;
            fprintf(O,"%d",num);
            for(int i=0;i<m;i++)if(weights[i])fprintf(O," %"PRId64" %u %u",weights[i],bas[i].f,bas[i].j);
            fputc('\n',O);
        }else{
            fprintf(O,"0\n");
            if(failed++<12)fprintf(stderr,"retry n=%d k=%d idx=%d graph=%d\n",n,m-n,idx,gid);
        }
        idx++;
    }
    ENSURE(idx>0&&feof(F)&&!ferror(F)&&!ferror(O));
    ENSURE(fclose(O)==0);fclose(G);fclose(F);
    if(argc==8)printf("BOUND n=%d k=%d target=%d/%d pure=%"PRId64" fallback=%d\n",n,m-n,num0,den0,triples,miss);
    printf("n=%d k=%d points=%d no-extra=%"PRId64" fail=%d terms=%lld pivots=%"PRId64" prices=%"PRId64" seconds=%.2f\n",
           n,m-n,idx,fast_count,failed,nt,pivots,full_calls,(double)(clock()-t0)/CLOCKS_PER_SEC);
    return failed?3:0;
}
