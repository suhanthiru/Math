/* Exact local feasibility checks for the T8 experiment. The map and the
   obstruction are verified separately. This program looks only for witnesses
   on sets of two inputs together with the nine pins. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef struct {U lo,hi;} Wide;
static inline int pc(U x){return __builtin_popcountll(x);}
static inline int tz(U x){return __builtin_ctzll(x);}

static int intersects(int size,U *a,U *b){
    for(int j=0;j<size;j++)if(a[j]&b[j])return 1;
    return 0;
}
static inline U *ball(U *b,int w,int m,int h,int z){
    return b+((size_t)h*m+z)*w;
}
static int match(int w,int m,U *balls,U *a,U *b,int ax,int by,int h){
    /* Try keeping one of the two preferred labels. If that fails,
       use every candidate of the first row in turn. */
    if(intersects(w,a,ball(balls,w,m,h,by)))return 1;
    if(intersects(w,b,ball(balls,w,m,h,ax)))return 1;
    for(int j=0;j<w;j++){
        U r=a[j];
        while(r){
            int v=j*64+tz(r);r&=r-1;
            if(intersects(w,b,ball(balls,w,m,h,v)))return 1;
        }
    }
    return 0;
}
API int allpairs(int n,int m,U *X,U *Y,Wide *guide,Wide *doubled,
                 U *px,U *py,U *result,int limit) {
    const int w=(m+63)/64;
    int rc=0;
    U *members=calloc((size_t)n*w,sizeof(U));
    U *balls=calloc((size_t)39*m*w,sizeof(U));
    U *filters=calloc((size_t)9*39*w,sizeof(U));
    U *label=malloc((size_t)n*sizeof(U));
    int *index=malloc((size_t)n*sizeof(int));
    if(!members||!balls||!filters||!label||!index){rc=-1;goto done;}
    for(int t=0;t<9;t++)for(int v=0;v<m;v++){
        int h=pc(Y[v]^py[t]);
        if(h<=38)filters[(t*39+h)*w+v/64]|=UINT64_C(1)<<(v%64);
    }
    for(int t=0;t<9;t++)for(int h=1;h<=38;h++)for(int u=0;u<w;u++){
        filters[(t*39+h)*w+u]|=filters[(t*39+h-1)*w+u];
    }
    U nforced=0;
    for(int i=0;i<n;i++){
        U *r=members+(size_t)i*w;
        memset(r,255,w*sizeof(U));
        for(int t=0;t<9;t++){
            int h=pc(X[i]^px[t]);
            if(h>38){rc=-2;goto done;}
            U *f=filters+(t*39+h)*w;
            for(int j=0;j<w;j++)r[j]&=f[j];
        }
        int best=200,id=-1,count=0;
        for(int j=0;j<w;j++){
            U z=r[j];count+=pc(z);
            while(z){
                int v=64*j+tz(z);z&=z-1;
                int g=pc(doubled[v].lo^guide[i].lo)+pc(doubled[v].hi^guide[i].hi);
                if(g<best){id=v;best=g;}
            }
        }
        if(id<0){rc=1;result[0]=i;goto done;}
        if(count==1)nforced++;
        label[i]=Y[id];index[i]=id;
        for(int t=0;t<9;t++)if(pc(label[i]^py[t])>pc(X[i]^px[t])){rc=-3;goto done;}
    }
    fprintf(stderr,"%d singletons, %llu single choices in folded label set at %.1f s\n",n,(unsigned long long)nforced,(double)clock()/CLOCKS_PER_SEC);
    fflush(stderr);
    for(int a=0;a<m;a++)for(int b=0;b<m;b++){
        int d=pc(Y[a]^Y[b]);if(d>38)continue;
        ball(balls,w,m,d,a)[b/64]|=UINT64_C(1)<<(b%64);
    }
    for(int d=1;d<=38;d++)for(int a=0;a<m;a++){
        U *r=ball(balls,w,m,d,a),*p=ball(balls,w,m,d-1,a);
        for(int j=0;j<w;j++)r[j]|=p[j];
    }
    U total=0,other=0;
    const int chunk=1536;
    double end=(double)clock()/CLOCKS_PER_SEC+limit;
    for(int first=0;first<n;first+=chunk){
        if(first%(32*chunk)==0){
            fprintf(stderr,"prefix %d, pairs %llu, alternative %llu, %.1f s\n",first,(unsigned long long)total,(unsigned long long)other,(double)clock()/CLOCKS_PER_SEC);
            fflush(stderr);
        }
        if((double)clock()/CLOCKS_PER_SEC>end){rc=-4;goto done;}
        for(int prev=0;prev<=first;prev+=chunk){
            int hi=first+chunk<n?first+chunk:n;
            for(int x=first;x<hi;x++){
                int stop=prev+chunk<x?prev+chunk:x;
                U p=label[x],q=X[x];
                total+=stop-prev;
                for(int y=prev;y<stop;y++){
                    int d=pc(q^X[y]);
                    if(pc(p^label[y])<=d)continue;
                    other++;
                    if(!match(w,m,balls,members+(size_t)x*w,members+(size_t)y*w,index[x],index[y],d)){
                        rc=2;result[0]=x;result[1]=y;goto done;
                    }
                }
            }
        }
    }
    result[0]=total;result[1]=other;result[2]=nforced;
done:
    free(index);free(label);free(filters);free(balls);free(members);
    return rc;
}
