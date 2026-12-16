/* Fast search for rooted complementary laws at a prime quartic.
 * Search only. Every term is checked independently in check_local.py.
 * Most roots can give every child the same uniform distribution.
 */
#include <stdlib.h>
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <math.h>
#include <string.h>
#include <time.h>
#define V 18
#define M (V*2)
#define N (V*5+4)
#define L (1<<16)
#define bt(k) (UINT64_C(1)<<(k))
#define CHECK(e) do{if(!(e)){fprintf(stderr,"root_fast at graph %d line %d\n",id,__LINE__);exit(2);}}while(0)
typedef uint64_t bits;
typedef int64_t count;
static int n,m,id,x[M],y[M],p;
static bits star[V],all;
static int first(bits s){return __builtin_ctzll(s);}
static int size(bits s){return __builtin_popcountll(s);}
static unsigned nfac;
static void decode(const char *s){
    int j=0;
    CHECK(s[0]==n+63);
    memset(star,0,sizeof(star));
    for(int a=1;a<n;a++)for(int b=0;b<a;b++,j++)if((s[1+j/6]-63)&(32>>(j%6))){
        int e=first(~all);
        CHECK(e<m);
        all|=bt(e);
        star[a]|=bt(e);star[b]|=bt(e);
        x[e]=b;y[e]=a;
    }
    CHECK(all==bt(m)-1);
    for(int a=0;a<n;a++)CHECK(size(star[a])==4);
}
typedef struct {bits f; unsigned char row[V];} parity;
static parity fac[L];
static int class(bits f,bits st){
    bits r=f&st;
    if(!r||r==st)return 3;
    CHECK(size(r)==2);
    bits other=st&(st-1);
    if(r&(st^other))r^=(st^other);else r^=other;
    return size((r-1)&other);
}
static void factors(bits f,bits avail,bits left){
    while(left){
        int v=-1,best=9;
        for(bits l=left;l;l&=l-1){
            int u=first(l),i=size(star[u]&f),a=size(star[u]&avail);
            if(i>2||i+a<2)return;
            if(i==2||i+a==2){v=u;break;}
            if(a<best){best=a;v=u;}
        }
        left^=bt(v);
        bits t=avail&star[v];
        avail^=t;
        int k=2-size(star[v]&f);
        if(!k)continue;
        if(k==size(t)){f|=t;continue;}
        if(k==1)for(;t;t&=t-1)factors(f|(t&-t),avail,left);
        else for(;t;t&=t-1)for(bits r=t&(t-1);r;r&=r-1)
            factors(f|(t&-t)|(r&-r),avail,left);
        return;
    }
    CHECK(nfac<L);
    parity *t=&fac[nfac++];
    t->f=f;
    for(int i=0;i<n;i++)t->row[i]=3*i+class(f,star[i]);
}
typedef struct {
    unsigned char row[V+5];
    int k,defect;
    bits f,a,b;
} term;
static term A[L];
static int d,num,uniform;
static int ok[N],base[N];
static double B[N][N+1],price[N];
static uint64_t hseed;
static bits choose(bits s){
    hseed=hseed*UINT64_C(0xd1342543de82ef95)+29;
    int i=(int)((hseed>>30)%size(s));
    while(i-->0)s&=s-1;
    return s&-s;
}
static int connect(bits f,bits *extra,int cap){
    bits closed=bt(p==0),more=closed;
    int spent=0;
    *extra=0;
    while(1){
        while(more){
            int a=first(more);
            more^=bt(a);
            for(bits edges=star[a]&f;edges;edges&=edges-1){
                int e=first(edges),b=x[e]^y[e]^a;
                if(b!=p&&!(closed&bt(b))){more|=bt(b);closed|=bt(b);}
            }
        }
        if(closed==((bt(n)-1)^bt(p)))return spent;
        if(spent>=cap)return -1;
        bits edges=0;
        for(bits v=closed;v;v&=v-1)edges^=star[first(v)];
        edges&=~star[p];
        if(!edges)return -1;
        bits link=choose(edges);
        *extra|=link;spent++;
        int e=first(link);
        int v=(closed&bt(x[e]))?y[e]:x[e];
        more=bt(v);closed|=more;
    }
}
static void collect(unsigned nf,int cap,int copies){
    num=0;
    for(unsigned j=0;j<nfac;j++){
        parity *t=fac+j;
        bits f=t->f;
        for(int rep=0;rep<copies;rep++){
            bits a,b;
            int ac=connect(f,&a,cap);
            if(ac<0)break;
            int bc=connect(all^f,&b,cap-ac);
            if(bc<0)continue;
            CHECK(num<L);
            term *r=A+num++;
            r->k=n;r->defect=(j>=nf);
            r->f=f;r->a=a;r->b=b;
            memcpy(r->row,t->row,n);
            if(j>=nf)r->row[p]=3*n;
            for(bits z=a|b;z;z&=z-1)r->row[r->k++]=3*n+1+first(z);
            if(!(a|b))break;
        }
        if(j+1==nf)uniform=num;
    }
}
static count gcd(count a,count b){
    while(b){count r=a%b;a=b;b=r;}
    return a;
}
static FILE *out;
static int nterms,maximum;
static int save(void){
    count denom=1;
    for(int i=0;i<d;i++)if(base[i]>=0&&B[i][d]>1e-8){
        double v=B[i][d]*denom;
        if(fabs(v-round(v))<1e-4)continue;
        int j;
        for(j=2;j<10000;j++)if(fabs(v*j-round(v*j))<1e-4)break;
        if(j==10000||j*denom>100000000)return 0;
        denom*=j;
    }
    count tally[N]={0},weights[N],g=0;
    int nn=0;
    for(int i=0;i<d;i++)if(base[i]>=0&&B[i][d]>1e-8){
        if(B[i][d]>7)return 0;
        count w=llround(B[i][d]*denom);
        if(w<1)return 0;
        weights[i]=w;g=gcd(g,w);nn++;
        term *t=A+base[i];
        for(int j=0;j<t->k;j++)tally[t->row[j]]+=w;
    }
    if(!nn)return 0;
    for(int i=0;i<d;i++){
        if(tally[i]>ok[i]*denom)return 0;
        if(i<=3*n&&tally[i]!=ok[i]*denom)return 0;
    }
    if(nn>maximum)maximum=nn;
    nterms+=nn;
    fputc('[',out);
    int started=0;
    for(int i=0;i<d;i++)if(base[i]>=0&&B[i][d]>1e-8){
        term *t=A+base[i];
        fprintf(out,"%s[%"PRId64",%"PRIu64",%"PRIu64",%"PRIu64"]",
                started?",":"",weights[i]/g,t->f,t->a,t->b);
        started++;
    }
    fputc(']',out);return 1;
}
static count steps;
static int linear(int h){
    int cols=h<0?uniform:num;
    d=5*n+1;
    memset(B,0,sizeof(B));
    for(int i=0;i<d;i++){
        B[i][i]=1;price[i]=0;base[i]=-1;ok[i]=i<3*n?2:1;
    }
    if(h<0)ok[3*n]=0;
    else for(int i=0;i<3;i++)ok[3*p+i]=i==h?3:1;
    for(int i=0;i<d;i++)B[i][d]=ok[i];
    double total=0;
    for(int step=0;step<400;step++){
        if(total>6-1e-7)return save();
        steps++;
        int best=-1,slack=-1;
        double delta=1e-8;
        for(int j=0;j<cols;j++){
            term *t=A+j;
            double s=1;
            for(int a=0;a<t->k;a++)s-=price[t->row[a]];
            if(s>delta+1e-9){best=j;delta=s;}
        }
        for(int i=0;i<d;i++)if(-price[i]>delta+1e-9){slack=i;best=-1;delta=-price[i];}
        if(best<0&&slack<0)return 0;
        double dir[N],val=1e100,favor=0;
        int target=-1;
        for(int i=0;i<d;i++){
            double s=0;
            if(best<0)s=B[i][slack];
            else for(int a=0;a<A[best].k;a++)s+=B[i][A[best].row[a]];
            dir[i]=s;
            if(s<=1e-8)continue;
            double z=B[i][d]/s;
            if(z<val-1e-8||(z<val+1e-8&&s>favor+1e-9)){val=z;target=i;favor=s;}
        }
        if(target<0)return 0;
        base[target]=best;
        double *z=B[target];
        for(int i=0;i<=d;i++)z[i]/=dir[target];
        for(int i=0;i<d;i++)if(target!=i&&fabs(dir[i])>1e-10){
            double *r=B[i],a=dir[i];
            for(int k=0;k<=d;k++)r[k]-=a*z[k];
        }
        for(int i=0;i<d;i++)price[i]+=delta*z[i];
        total+=delta*z[d];
    }
    return 0;
}
int main(int argc,char **argv){
    CHECK(argc>=4&&argc<=6);
    n=atoi(argv[1]);m=n*2;CHECK(n>=5&&n<=V);
    FILE *graph=fopen(argv[2],"r");
    out=fopen(argv[3],"wb");CHECK(graph&&out);
    int start=argc>=5?atoi(argv[4]):0;
    int stop=argc>=6?atoi(argv[5]):100000000;
    int rejected[4]={0},unresolved=0;
    int modes[4]={0};
    clock_t t=clock();
    char s[256];
    for(id=0;id<stop&&fgets(s,sizeof(s),graph);id++){
        if(id<start)continue;
        all=0;decode(s);nfac=0;factors(0,all^1,bt(n)-1);
        unsigned nf=nfac;
        hseed=(uint64_t)id+1;
        int fail=0;
        fprintf(out,"[%d,[",id);
        for(p=0;p<n;p++){
            if(p)fputc(',',out);
            fputc('[',out);
            nfac=nf;
            factors(0,all^star[p],(bt(n)-1)^bt(p));
            int mode=0;
            collect(nf,1,1);
            for(int h=-1;h<3;h++){
                if(h>=0)fputc(',',out);
                int success=linear(h);
                while(!success&&mode<2){
                    mode++;
                    collect(nf,mode+1,mode==1?1:3);
                    success=linear(h);
                }
                if(!success){
                    fputs("[]",out);fail++;rejected[h+1]++;
                }else modes[mode]++;
            }
            fputc(']',out);
        }
        fputs("]]\n",out);
        unresolved+=fail>0;
        if((id-start)%1000==999)
            fprintf(stderr,"root %d failed %d through %d %.1f sec\n",n,unresolved,id,(double)(clock()-t)/CLOCKS_PER_SEC);
    }
    CHECK(!ferror(out)&&!ferror(graph)&&fclose(out)==0);fclose(graph);
    printf("ROOT_FAST n=%d first=%d end=%d rejected=%d,%d,%d,%d graphs_left=%d modes=%d,%d,%d terms=%d peak=%d steps=%"PRId64" seconds=%.03f\n",
        n,start,id,rejected[0],rejected[1],rejected[2],rejected[3],unresolved,modes[0],modes[1],modes[2],nterms,maximum,steps,(double)(clock()-t)/CLOCKS_PER_SEC);
    return 0;
}
