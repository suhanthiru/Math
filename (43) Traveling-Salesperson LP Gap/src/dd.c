/* Exact small-support enumeration. See notes/sparse.md for the proof.
 * Input is one graph6 file of simple supports, all of order n and size n+k.
 * Output: 0-based graph index, common denominator, positive numerators in
 * graph6 edge order (increasing larger endpoint, then smaller endpoint).
 * No floating point. All capacity or arithmetic limits are fatal.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
#include <limits.h>

typedef uint32_t mask;
typedef uint64_t word;
typedef int64_t i64;
#define N 22
#define M 31
#define WIDTH 2
#define MAXCOORD 10000000
#define CHECK(P) do {if (!(P)){fprintf(stderr,"dd:%d graph=%d check failed: %s\n",__LINE__,graph_id,#P);exit(2);}}while(0)
static int n,k,m,graph_id;
static int U[M],V[M],deg[N];
static mask inc[N];
static inline int pop(mask x){return __builtin_popcount(x);}
static inline int low(mask x){return __builtin_ctz(x);}
static inline mask bt(int i){return (mask)1<<i;}
static inline int other(int e,int v){return U[e]^V[e]^v;}
static i64 gcd64(i64 a,i64 b){
    if(a<0)a=-a;
    if(b<0)b=-b;
    while(b){i64 r=a%b;a=b;b=r;}return a;
}

static void read_graph(char *s){
    CHECK((int)strcspn(s,"\r\n")==1+(n*(n-1)/2+5)/6 && s[0]==63+n);
    memset(inc,0,sizeof(inc));memset(deg,0,sizeof(deg));
    int b=0,e=0;
    for(int j=0;j<n;j++)for(int i=0;i<j;i++,b++){
        int c=s[1+b/6]-63;
        CHECK(c>=0&&c<64);
        if(c>>(5-b%6)&1){
            CHECK(e<m);
            U[e]=i;V[e]=j;
            inc[i]|=bt(e);inc[j]|=bt(e);
            deg[i]++;deg[j]++;e++;
        }
    }
    CHECK(e==m);
    for(int i=0;i<n;i++)CHECK(deg[i]>=3);
}

typedef struct {int32_t a[M+1];word act[WIDTH];i64 eval;} ray;
typedef struct {ray *p; int len,cap;} list;
static list A,B;
static int ineq,dim,peak,maxineq,maxval;
static i64 pairs,tests,intersections;
static ray* add(list *l){
    if(l->len==l->cap){
        CHECK(l->cap<4000000);
        l->cap=l->cap?l->cap*2:512;
        l->p=(ray*)realloc(l->p,(size_t)l->cap*sizeof(ray));CHECK(l->p);
    }
    return l->p+(l->len++);
}
static void mark(ray *r,int i){
    CHECK(i<64*WIDTH);
    r->act[i/64]|=UINT64_C(1)<<(i%64);
}
static int marked(ray *r,int i){
    return (r->act[i/64]>>(i%64))&1;
}

/* Parameterize all equality solutions by a spanning tree, and also one
 * same-color edge if not bipartite. Coordinates are y=1-x and scale z.
 * At an affine point sum_{e incident v} y_e=(deg(v)-2)z.
 */
static mask init(void){
    int parent[N],sign[N]={0},order[N],cnt=1;
    mask basis=0;
    order[0]=0; sign[0]=1;
    for(int j=0;j<cnt;j++){
        int v=order[j];
        for(mask s=inc[v];s;s&=s-1){
            int e=low(s),u=other(e,v);
            if(!sign[u]){
                sign[u]=-sign[v]; order[cnt++]=u;parent[u]=e;basis|=bt(e);
            }
        }
    }
    CHECK(cnt==n);
    int fixed=-1;
    for(int e=0;e<m;e++)if(sign[U[e]]==sign[V[e]]){fixed=e;basis|=bt(e);break;}
    int imbalance=0; for(int i=0;i<n;i++)imbalance+=sign[i]*(deg[i]-2);
    A.len=0;
    if(fixed<0&&imbalance!=0)return 0;
    for(int f=0;f<=m;f++)if(!(basis&bt(f))){
        int rem[N],total=0;
        ray *r=add(&A);memset(r,0,sizeof(ray));r->a[f]=2;
        for(int i=0;i<n;i++){
            rem[i]= f==m ? 2*(deg[i]-2) : (inc[i]&bt(f)?-2:0);
            total+=sign[i]*rem[i];
        }
        if(fixed>=0){
            CHECK(total%2==0);
            int val=(total/2)*sign[U[fixed]];
            r->a[fixed]=val;rem[U[fixed]]-=val;rem[V[fixed]]-=val;
        }
        for(int j=n-1;j>0;j--){
            int v=order[j],e=parent[v];r->a[e]=rem[v];
            rem[other(e,v)]-=rem[v];
        }
        CHECK(rem[0]==0);
        for(int i=0;i<=m;i++)CHECK(abs(r->a[i])<=MAXCOORD);
    }
    dim=ineq=A.len;
    for(int j=0;j<A.len;j++)for(int h=0;h<A.len;h++)if(j!=h)mark(&A.p[j],h);
    return basis;
}

/* Intersect the cone with eval >= 0. Opposite rays generate an edge iff
 * their common zero set is contained in no third ray's zero set.
 * Counts of tight inequalities are used only as a necessary condition.
 */
static void clip(mask support,int zcoeff,int mul){
    int pos=0,neg=0,frequencies[64*WIDTH]={0};
    for(int t=0;t<A.len;t++){
        ray *x=A.p+t;
        i64 val=(i64)zcoeff*x->a[m];
        for(mask s=support;s;s&=s-1)val+=(i64)mul*x->a[low(s)];
        x->eval=val;
        if(val<0)neg++;else if(val>0)pos++;
    }
    if(!neg)return;
    if(!pos){
        int d=0;
        for(int t=0;t<A.len;t++)if(!A.p[t].eval)A.p[d++]=A.p[t];
        A.len=d;
        /* All survivors already lie on this equality. Its zero set
           cuts no additional face of the remaining cone. */
        return;
    }
    CHECK(ineq<64*WIDTH);
    B.len=0;
    for(int i=0;i<A.len;i++){
        ray *x=A.p+i;
        if(x->eval>=0){
            ray *y=add(&B);
            *y=*x;if(!x->eval)mark(y,ineq);
        }
        for(int w=0;w<WIDTH;w++)for(word a=x->act[w];a;a&=a-1)
            frequencies[w*64+__builtin_ctzll(a)]++;
    }
    for(int i=0;i<A.len;i++)if(A.p[i].eval<0){
        ray *x=A.p+i;
        for(int j=0;j<A.len;j++)if(A.p[j].eval>0){
            ray *y=A.p+j;word common[WIDTH];int nh=0;
            pairs++;
            for(int w=0;w<WIDTH;w++){
                common[w]=x->act[w]&y->act[w];nh+=__builtin_popcountll(common[w]);
            }
            if(nh<dim-2)continue;
            int extra=0,smallest=A.len+1;
            for(int w=0;w<WIDTH;w++)for(word a=common[w];a;a&=a-1){
                int f=frequencies[64*w+__builtin_ctzll(a)];
                if(f<smallest)smallest=f;
            }
            if(smallest>2){
                for(int g=0;g<A.len;g++)if(g!=i&&g!=j){
                    tests++;
                    ray *r=A.p+g;
                    if((common[0]&~r->act[0])==0&&(common[1]&~r->act[1])==0){
                        extra=1;break;
                    }
                }
            }
            if(extra)continue;
            ray *u=add(&B);memcpy(u->act,common,sizeof(common));mark(u,ineq);
            intersections++;
            /* Coordinates <= 10^7, |eval| <= 62*10^7. Raw coordinates
               bounded by 124*10^14 < INT64_MAX. */
            i64 v[M+1],g=0;
            for(int a=0;a<=m;a++){
                v[a]=x->a[a]*y->eval-y->a[a]*x->eval;
                g=gcd64(g,v[a]);
            }
            CHECK(g>0);
            for(int a=0;a<=m;a++){
                i64 t=v[a]/g;CHECK(t>=-MAXCOORD&&t<=MAXCOORD);
                u->a[a]=(int32_t)t;
                if(abs(u->a[a])>maxval)maxval=abs(u->a[a]);
            }
        }
    }
    list temp=A;A=B;B=temp;
    ineq++;
    if(A.len>peak)peak=A.len;
    if(ineq>maxineq)maxineq=ineq;
}

static mask *cuts;
static int numcuts;
/* Cut violations with a vertex of internal degree <=1 can be peeled to
 * smaller violations, decreasing the number of crossing support edges.
 * A cut with >= k+2 edges has x-value >=2 by sum y = k.
 */
static void extra_cuts(void){
    numcuts=0;
    mask T=0;
    for(mask j=1;j<bt(n-1);j++){
        T^=inc[low(j)];
        if(pop(T)>=k+2)continue;
        int ok=1;
        for(int i=0;i<n;i++)if(pop(inc[i]&~T)<2){ok=0;break;}
        if(ok)cuts[numcuts++]=T;
    }
    for(int r=0;r<=k+1;r++)for(int j=0;j<numcuts&&A.len;j++)if(pop(cuts[j])==r)
        clip(cuts[j],r-2,-1);
}

static int solve(FILE *out){
    mask basis=init();
    if(!A.len)return 0;
    for(mask s=basis;s&&A.len;s&=s-1)clip(bt(low(s)),0,1);
    if(!A.len)return 0;
    for(int e=0;e<m&&A.len;e++){
        /* y_e<=z is automatic if there is a cubic endpoint. */
        if(deg[U[e]]>3 && deg[V[e]]>3)clip(bt(e),1,-1);
    }
    if(!A.len)return 0;
    extra_cuts();
    int found=0;
    for(int i=0;i<A.len;i++){
        ray *x=A.p+i;int z=x->a[m],keep=1;
        CHECK(z>0);
        i64 g=z;
        for(int e=0;e<m;e++){
            CHECK(x->a[e]>=0 && x->a[e]<=z);
            if(x->a[e]==z)keep=0;
            g=gcd64(g,x->a[e]);
        }
        if(!keep)continue;
        found++;
        fprintf(out,"%d %d",graph_id,z/(int)g);
        for(int e=0;e<m;e++)fprintf(out," %d",(z-x->a[e])/(int)g);
        fputc('\n',out);
    }
    return found;
}

int main(int argc,char **argv){
    if(argc!=5){fprintf(stderr,"dd n k input.g6 output.txt\n");return 2;}
    n=atoi(argv[1]);k=atoi(argv[2]);m=n+k;
    CHECK(n>=6&&n<=N&&k>0&&m<=M);
    cuts=malloc((size_t)bt(n-1)*sizeof(mask));CHECK(cuts);
    FILE *in=fopen(argv[3],"r"),*out=fopen(argv[4],"wb");
    CHECK(in&&out);
    char line[256];i64 points=0;int active=0;clock_t started=clock();
    while(fgets(line,sizeof(line),in)){
        read_graph(line);
        int z=solve(out);
        points+=z;active+=(z>0);graph_id++;
    }
    CHECK(graph_id>0&&feof(in)&&!ferror(in)&&!ferror(out));
    CHECK(fclose(in)==0&&fclose(out)==0);
    printf("n=%d k=%d graphs=%d active=%d full=%"PRId64" peak=%d ineq=%d maxcoord=%d pairs=%"PRId64" tests=%"PRId64" new=%"PRId64" seconds=%.2f\n",
           n,k,graph_id,active,points,peak,maxineq,maxval,pairs,tests,intersections,
           (double)(clock()-started)/CLOCKS_PER_SEC);
    free(cuts);free(A.p);free(B.p);
    return 0;
}
