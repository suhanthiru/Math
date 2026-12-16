/* Search for uniform complementary 2-factor mixtures in a simple quartic.
 * A factor must additionally pass the 6-spanning-tree partition criterion.
 * The simplex proposes integer counts. All acceptance tests are exact.
 * Input graph6, one output line per graph: count followed by weight,mask
 * pairs. Zero means that an unrestricted local certificate is needed.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
#include <math.h>
typedef uint64_t bits;
typedef int64_t i64;
#define N 20
#define M (N*2)
#define L (N*3)
#define FMAX 65536
#define BIT(t) (UINT64_C(1)<<(t))
#define R(test) do{if(!(test)){fprintf(stderr,"center %d at %d\n",__LINE__,id);exit(2);}}while(0)
static int id,n,m,d,eu[M],ev[M],nb[N][4],slot[N][4],deg[N];
static bits star[N],full;
static int pop(bits b){return __builtin_popcountll(b);}
static int low(bits b){return __builtin_ctzll(b);}
static i64 gcd(i64 a,i64 b){while(b){i64 g=a%b;a=b;b=g;}return a;}
static void decode(char *s){
    R(s[0]==n+63);
    int edge=0,t=0;
    memset(deg,0,sizeof(deg));memset(star,0,sizeof(star));
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++)if((s[1+t/6]-63)&(32>>(t%6))){
        R(edge<m&&deg[i]<4&&deg[j]<4);
        eu[edge]=i;ev[edge]=j;
        slot[i][deg[i]]=edge;slot[j][deg[j]]=edge;
        nb[i][deg[i]++]=j;nb[j][deg[j]++]=i;
        star[i]|=BIT(edge);star[j]|=BIT(edge);
        edge++;
    }
    R(edge==m);
    for(int i=0;i<n;i++)R(deg[i]==4);
}
/* Test the partition inequalities by the equivalent subset cut sum over
 * all partitions. k is the number of components of the 2-factor. */
static int parts(int i,int k,int r,int *color,int between,int edges[8][8]){
    if(i==k)return between>=6*(r-1);
    for(int a=0;a<=r;a++){
        int add=0;
        for(int j=0;j<i;j++)if(color[j]!=a)add+=edges[j][i];
        color[i]=a;
        if(!parts(i+1,k,r+(a==r),color,between+add,edges))return 0;
    }
    return 1;
}
static int good(bits f){
#ifdef NO_PACKING
    (void)f;
    return 1;
#endif
    int label[N],k=0;
    bits seen=0;
    for(int i=0;i<n;i++)if(!(seen&BIT(i))){
        int v=i,prev=-1;
        do{
            label[v]=k;seen|=BIT(v);
            bits t=star[v]&f;
            if(prev>=0)t^=BIT(prev);
            int a=low(t);
            v^=eu[a]^ev[a];prev=a;
        }while(v!=i);
        k++;
    }
    if(k<=2)return 1; /* prime input has no nontrivial cut below six */
    int edges[8][8]={{0}},color[8]={0},total=0;
    for(bits s=f^full;s;s&=s-1){
        int a=low(s),i=label[eu[a]],j=label[ev[a]];
        if(i!=j){edges[i][j]++;edges[j][i]++;total++;}
    }
    if(total<6*(k-1))return 0;
    return k==3||parts(1,k,1,color,0,edges);
}
typedef struct {bits f,code;unsigned char row[N];} term;
static term A[FMAX];
static int len;
static bits triangles[2*N];
static int ntri;
static void add(bits f){
    if(!good(f)||!good(full^f))return;
    R(len<FMAX);
    term *t=A+len++;
    t->code=0;t->f=f;
    for(int i=0;i<n;i++){
        bits s=star[i]&f;
        if(!(s&BIT(slot[i][0])))s^=star[i];
        int j=low(s&(s-1));
        int p=3*i+(j==slot[i][1]?0:j==slot[i][2]?1:2);
        t->row[i]=p;t->code|=BIT(p);
    }
}
static void enumerate(bits chosen,bits unused,bits vertices){
    while(vertices){
        int v=-1,score=-1;
        for(bits V=vertices;V;V&=V-1){
            int i=low(V);
            int a=pop(star[i]&chosen),b=pop(star[i]&unused);
            if(a>2||a+b<2)return;
            if(a==2||a+b==2){v=i;score=10;break;}
            int cost=4-b;
            if(cost>score){score=cost;v=i;}
        }
        vertices^=BIT(v);
        bits x=star[v]&unused;
        unused^=x;
        int need=2-pop(star[v]&chosen);
        if(!need)continue;
        if(need==pop(x)){chosen|=x;continue;}
        if(need==1)for(bits y=x;y;y&=y-1)enumerate(chosen|(y&-y),unused,vertices);
        else for(bits y=x;y;y&=y-1)for(bits z=y&(y-1);z;z&=z-1)
            enumerate(chosen|(y&-y)|(z&-z),unused,vertices);
        return;
    }
#ifndef INCLUDE_TRIANGLES
    for(int i=0;i<ntri;i++){
        bits x=triangles[i]&chosen;
        if(x==0||x==triangles[i])return;
    }
#endif
    add(chosen);
}

static int count;
static bits finalF[L];
static i64 finalW[L];
static int triple(void){
    if(n%2)return 0;
    for(int i=0;i<len;i++)for(int j=0;j<i;j++)if(!(A[i].code&A[j].code)){
        bits t=A[i].f^A[j].f;
        if(!good(t)||!good(full^t))continue;
        finalF[0]=A[i].f;finalF[1]=A[j].f;finalF[2]=t;
        finalW[0]=finalW[1]=finalW[2]=1;count=3;
        return 1;
    }
    return 0;
}
static double B[L][L+1],price[L];
static int basic[L];
static int rational(void){
    i64 denom=1;
    for(int i=0;i<d;i++)if(basic[i]>=0&&B[i][d]>1e-8){
        double g=B[i][d]*denom;
        if(fabs(g-round(g))<=1e-5)continue;
        int j;
        for(j=2;j<50000;j++)if(fabs(g*j-round(g*j))<1e-5)break;
        if(j==50000||j*denom>100000000)return 0;
        denom*=j;
    }
    i64 tally[L]={0},g=0;
    count=0;
    for(int i=0;i<d;i++)if(basic[i]>=0&&B[i][d]>1e-8){
        if(B[i][d]>2)return 0;
        i64 w=llround(B[i][d]*denom);
        if(w<1)return 0;
        term *t=A+basic[i];
        for(int a=0;a<n;a++)tally[t->row[a]]+=w;
        finalF[count]=t->f;finalW[count]=w;count++;
        g=gcd(g,w);
    }
    if(!count)return 0;
    for(int i=0;i<d;i++)if(tally[i]!=denom)return 0;
    for(int i=0;i<count;i++)finalW[i]/=g;
    return 1;
}
static i64 steps=0;
static int solve(void){
    bits all=0;
    for(int j=0;j<len;j++)all|=A[j].code;
    if(all!=BIT(d)-1)return 0;
    memset(B,0,sizeof(B));memset(price,0,sizeof(price));
    for(int i=0;i<d;i++){B[i][i]=B[i][d]=1;basic[i]=-1;}
    double val=0;
    for(int r=0;r<500;r++){
        steps++;
        if(val>3-1e-7)return rational();
        double delta=1e-8;
        int t=-1,slack=-1;
        for(int j=0;j<len;j++){
            double s=1;
            for(int h=0;h<n;h++)s-=price[A[j].row[h]];
            if(s>delta+1e-9){delta=s;t=j;}
        }
        for(int j=0;j<d;j++)if(-price[j]>delta+1e-9){
            t=-1;slack=j;delta=-price[j];
        }
        if(t<0&&slack<0)return 0;
        double dir[L],best=1e100,favor=0;
        int p=-1;
        for(int i=0;i<d;i++){
            double s=0;
            if(t<0)s=B[i][slack];
            else for(int j=0;j<n;j++)s+=B[i][A[t].row[j]];
            dir[i]=s;
            if(s<=1e-8)continue;
            double y=B[i][d]/s;
            if(y<best-1e-9||(y<=best+1e-9&&s>favor+1e-9)){best=y;favor=s;p=i;}
        }
        if(p<0)return 0;
        basic[p]=t;
        for(int j=0;j<=d;j++)B[p][j]/=dir[p];
        for(int i=0;i<d;i++)if(i!=p&&fabs(dir[i])>1e-10)
            for(int j=0;j<=d;j++)B[i][j]-=dir[i]*B[p][j];
        for(int j=0;j<d;j++)price[j]+=delta*B[p][j];
        val+=delta*B[p][d];
    }
    return 0;
}
int main(int argc,char **argv){
    R(argc>=4&&argc<=5);
    n=atoi(argv[1]);m=2*n;d=3*n;
    R(n>=5&&n<=N);full=BIT(m)-1;
    int limit=argc==5?atoi(argv[4]):1000000000;
    clock_t start=clock();
    FILE *src=fopen(argv[2],"r"),*dst=fopen(argv[3],"wb");R(src&&dst);
    char buf[256];i64 simple=0,fail=0,terms=0,tot=0;
    int most=0;
    while(id<limit&&fgets(buf,sizeof(buf),src)){
        decode(buf);
        len=0;ntri=0;
        for(int e=0;e<m;e++){
            int u=eu[e],v=ev[e];
            for(int i=0;i<4;i++)if(nb[u][i]>v)for(int j=0;j<4;j++)
                if(nb[u][i]==nb[v][j]){
                    R(ntri<2*N);
                    triangles[ntri++]=BIT(e)|BIT(slot[u][i])|BIT(slot[v][j]);
                }
        }
        enumerate(0,full^BIT(0),BIT(n)-1);
        tot+=len;if(len>most)most=len;
        int ok=triple();simple+=ok;
        if(!ok)ok=solve();
        if(!ok){
            if(fail++<10)fprintf(stderr,"exception n=%d index=%d factors=%d\n",n,id,len);
            fputs("0\n",dst);
        }else{
            fprintf(dst,"%d",count);
            for(int j=0;j<count;j++)fprintf(dst," %"PRId64" %"PRIu64,finalW[j],finalF[j]);
            fputc('\n',dst);
            terms+=count;
        }
        id++;
    }
    R(id>0&&!ferror(src)&&!ferror(dst)&&fclose(dst)==0);
    fclose(src);
    printf("CENTER n=%d orders=%d triple=%"PRId64" exceptions=%"PRId64" terms=%"PRId64" steps=%"PRId64" columns=%"PRId64" peak=%d seconds=%.2f\n",
        n,id,simple,fail,terms,steps,tot,most,(double)(clock()-start)/CLOCKS_PER_SEC);
    return 0;
}
