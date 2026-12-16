/* Optional small-instance kernels. Inputs checked in Python first.
   cc -O3 -std=c11 -shared -fPIC src/kernels.c -o .work/kernels.so
   No solver, floating point, or metric assumption in these routines. */
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <limits.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t mask;
typedef int64_t cost;

static inline int first(mask m) {return __builtin_ctzll(m);}
static inline int pop(mask m) {return __builtin_popcountll(m);}
static inline mask bit(int i){return UINT64_C(1)<<i;}

API cost hk(int n,const cost* c,int32_t* tour) {
    if(n<3||n>21)return -1;
    for(int i=0;i<n*n;++i)if(c[i]<0||c[i]>=INT64_MAX/(2*n))return -1;
    const int r=n-1;
    const mask top=bit(r);
    cost* tab=(cost*)malloc((size_t)r*top*sizeof(cost));
    if(!tab)return -2;
    for(mask s=1;s<top;s++) {
        for(mask z=s;z;z&=z-1) {
            int j=first(z);
            mask a=s^bit(j);
            cost best=a?INT64_MAX:c[j+1];
            for(mask b=a;b;b&=b-1) {
                int i=first(b);
                cost val=tab[a*r+i]+c[(i+1)*n+j+1];
                if(val<best)best=val;
            }
            tab[s*r+j]=best;
        }
    }
    mask s=top-1;
    int prev=0;
    cost answer=0;
    tour[0]=0;
    for(int t=r;t;t--) {
        cost best=INT64_MAX;
        int choose=-1;
        for(mask z=s;z;z&=z-1){
            int j=first(z);
            cost val=tab[s*r+j]+c[(j+1)*n+prev];
            if(val<best){best=val;choose=j;}
        }
        if(t==r)answer=best;
        tour[t]=prev=choose+1;
        s^=bit(choose);
    }
    free(tab);
    return answer;
}

static inline int rep(int* p,int i){
    while(p[i]!=i){p[i]=p[p[i]];i=p[i];}
    return i;
}
static inline int unite(int* p,int i,int j){
    int a=rep(p,i),b=rep(p,j);
    if(a==b)return 0;
    p[b]=a;return 1;
}

/* Compute min length of a support walk with a given odd edge set, for
   every member of a binary cycle basis. Integer weights may be zero.
   The two words of output encode the single and doubled edges. */
API cost price(int n,int m,int k,const int32_t* edges,const cost* w,
               const mask* basis,mask* out,int forced) {
    if(n<3||n>63||m>63||k>30||k<1||!out)return -1;
    int ord[64]; mask units=0;
    for(int i=0;i<m;i++){
        if(w[i]<0||w[i]>=INT64_MAX/(2*m+1))return -1;
        if(forced && edges[3*i+2])units|=bit(i);
        int j=i;
        while(j&&w[ord[j-1]]>w[i]){ord[j]=ord[j-1];--j;}
        ord[j]=i;
    }
    const mask count=bit(k);
    mask f=0;
    cost best=INT64_MAX;
    for(mask i=0;i<count;i++){
        if(i)f^=basis[first(i)];
        mask d=units&~f;
        cost now=0;
        for(mask a=f;a;a&=a-1)now+=w[first(a)];
        for(mask a=d;a;a&=a-1)now+=2*w[first(a)];
        if(now>=best)continue;
        int p[64],need=n-1;
        for(int j=0;j<n;j++)p[j]=j;
        for(mask a=f|d;a&&need;a&=a-1){
            int e=first(a);
            need-=unite(p,edges[3*e],edges[3*e+1]);
        }
        for(int j=0;j<m&&need&&now<best;j++){
            int e=ord[j];
            if(unite(p,edges[3*e],edges[3*e+1])){
                d|=bit(e);now+=2*w[e];--need;
            }
        }
        if(!need&&now<best){best=now;out[0]=f;out[1]=d;}
    }
    return best;
}

/* Full cut enumeration for a nonnegative integer capacity matrix. */
API cost mincut(int n,const cost* cap,mask* side) {
    if(n<2||n>26)return -1;
    cost deg[32]={0};
    for(int v=0;v<n;v++)for(int u=0;u<n;u++){
        if(cap[n*v+u]<0||cap[n*v+u]>INT64_MAX/(4*n*n))return -1;
        deg[v]+=cap[n*v+u];
    }
    cost best=INT64_MAX,value=0;
    mask x=0;
    for(mask i=1;i<bit(n-1);i++){
        int v=first(i);cost diff=deg[v];
        for(mask s=x;s;s&=s-1)diff-=2*cap[n*v+first(s)];
        value+=(x&bit(v))?-diff:diff;
        x^=bit(v);
        if(value<best){best=value;*side=x;}
    }
    return best;
}

/* Test all cuts in batches of small unweighted simple regular graphs.
   Each input row stores the incident edge masks of the vertices. */
API int quartic(int n,int count,const mask* stars,uint8_t* ok){
    if(n<5||n>22)return -1;
    for(int r=0;r<count;r++){
        mask cur=0; ok[r]=1;
        for(mask t=1;t<bit(n-1);t++){
            cur^=stars[r*n+first(t)];
            if(pop(cur)<6){
                int k=pop(t^(t>>1));
                if(k>=2&&k<=n-2){ok[r]=0;break;}
            }
        }
    }
    return 0;
}
