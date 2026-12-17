/* Finite witness search on triples of merged T8 inputs and all pins.
   This file only handles Hamming masks. See triples.py for the inputs.

   For each word x choose a pin-compatible b[x]. A triple where all three
   pair tests pass needs no work. For a conflicting pair {x,y}, choose one
   repair (a,c) canonically, independent of the order of the endpoints.
   Its combination with b[z] works unless d(a,b[z]) > d(x,z) or
   d(c,b[z]) > d(y,z). The row for x visits every z failing the first
   test. The row for y visits every z failing the second. EACH such case
   has to exhibit a witness. Failure is a candidate for separate checking.
   Working on just a subset of rows gives no global verdict. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef struct {U lo,hi;} Wide;
typedef struct {U x,b;} Point;
enum { SHORT = 8, COLS = 13 };
typedef struct { int n, key[SHORT]; } First;
typedef struct { int a, y, c, d; } Repair;
typedef struct {
    int n, m, w, height;
    U *Y, *allow, *balls;
    First *first;
    Point *p;
    Repair *list;
    U *scratch;
} Data;
static inline int pc(U a){return __builtin_popcountll(a);}
static inline int tz(U a){return __builtin_ctzll(a);}
static inline U *dom(Data *s,int x){return s->allow + (size_t)s->w*x;}
static inline U *ball(Data *s,int a,int d){
    return s->balls+((size_t)d*s->m+a)*s->w;
}
static inline int preferred(Data *s,int i){return s->first[i].key[0];}
static int build(Data *s,int n,int m,int t,U *X,U *Y,U *PX,U *PY,Wide *guide,Wide *dbl,int *failed){
    s->n=n;s->m=m;s->Y=Y;s->w=(m+63)/64;
    int w=s->w,H=0;
    U mask=0;
    for(int x=0;x<n;x++)mask|=X[x];
    for(int k=0;k<t;k++)mask|=PX[k];
    s->height=H=pc(mask);
    U *pinballs=calloc((size_t)(H+1)*t*w,sizeof(U));
    s->balls=calloc((size_t)(H+1)*m*w,sizeof(U));
    s->allow=malloc((size_t)n*w*sizeof(U));
    s->first=malloc((size_t)n*sizeof(First));
    s->p=malloc((size_t)n*sizeof(Point));
    s->list=malloc((size_t)n*sizeof(Repair));
    s->scratch=malloc((size_t)2*w*sizeof(U));
    if(!pinballs||!s->balls||!s->allow||!s->first||!s->p||!s->list||!s->scratch){free(pinballs);return -2;}
    for(int a=0;a<t;a++)for(int b=0;b<t;b++)
        if(pc(PY[a]^PY[b])>pc(PX[a]^PX[b])){free(pinballs);return -3;}
    for(int k=0;k<t;k++){
        U *base=pinballs+(size_t)k*(H+1)*w;
        for(int j=0;j<m;j++){
            int d=pc(PY[k]^Y[j]);
            if(d<=H)base[d*w+j/64]|=(U)1<<(j%64);
        }
        for(int d=1;d<=H;d++)for(int j=0;j<w;j++)base[d*w+j]|=base[(d-1)*w+j];
    }
    for(int x=0;x<n;x++){
        U *D=dom(s,x);
        memset(D,255,w*sizeof(U));
        for(int k=0;k<t;k++){
            int d=pc(X[x]^PX[k]);
            U *f=pinballs+((size_t)k*(H+1)+d)*w;
            for(int j=0;j<w;j++)D[j]&=f[j];
        }
        First *p=&s->first[x];int score[SHORT];p->n=0;
        for(int j=0;j<w;j++)for(U z=D[j];z;z&=z-1){
            int id=64*j+tz(z);
            if(id>=m){free(pinballs);return -4;}
            int dist=pc(guide[x].lo^dbl[id].lo)+pc(guide[x].hi^dbl[id].hi);
            if(p->n==SHORT&&dist>=score[SHORT-1])continue;
            int r=p->n;
            if(r==SHORT)r--;
            else p->n++;
            while(r&&score[r-1]>dist){
                score[r]=score[r-1];p->key[r]=p->key[r-1];r--;
            }
            p->key[r]=id;score[r]=dist;
        }
        if(!p->n){free(pinballs);failed[0]=x;return 1;}
        s->p[x]=(Point){X[x],Y[p->key[0]]};
        for(int k=0;k<t;k++)if(pc(s->p[x].b^PY[k])>pc(X[x]^PX[k])){free(pinballs);return -5;}
    }
    free(pinballs);
    for(int a=0;a<m;a++)for(int b=0;b<m;b++){
        int d=pc(Y[a]^Y[b]);
        if(d<=H)ball(s,a,d)[b/64]|=(U)1<<(b%64);
    }
    for(int d=1;d<=H;d++)for(int a=0;a<m;a++){
        U *v=ball(s,a,d),*u=ball(s,a,d-1);
        for(int i=0;i<w;i++)v[i]|=u[i];
    }
    return 0;
}
static int intersect(int w,U *D,U *q){
    for(int i=0;i<w;i++){U z=D[i]&q[i];if(z)return (i<<6)+tz(z);}
    return -1;
}
static int joint(Data *s,U *A,U *B,int d,int *a,int *b){
    int w=s->w;
    for(int i=0;i<w;i++)for(U z=A[i];z;z&=z-1){
        int p=(i<<6)+tz(z);
        int q=intersect(w,B,ball(s,p,d));
        if(q>=0){*a=p;*b=q;return 1;}
    }
    return 0;
}
/* The call must receive the smaller word ID first. */
static int repair(Data *s,int x,int y,int d,int *a,int *b){
    First *fx=s->first+x,*fy=s->first+y;
    int p=fx->key[0],q=fy->key[0];
    for(int j=1;j<SHORT;j++){
        if(j<fx->n&&pc(s->Y[fx->key[j]]^s->Y[q])<=d){*a=fx->key[j];*b=q;return 1;}
        if(j<fy->n&&pc(s->Y[p]^s->Y[fy->key[j]])<=d){*a=p;*b=fy->key[j];return 1;}
    }
    int h=intersect(s->w,dom(s,x),ball(s,q,d));
    if(h>=0){*a=h;*b=q;return 1;}
    h=intersect(s->w,dom(s,y),ball(s,p,d));
    if(h>=0){*a=p;*b=h;return 1;}
    return joint(s,dom(s,x),dom(s,y),d,a,b);
}
static int order(const void *p,const void *q){
    const Repair *a=p,*b=q;
    return a->a!=b->a ? a->a-b->a : a->y-b->y;
}
static inline int can3(Data *s,int x,int a,int d,int b,int e){
    U *D=dom(s,x),*A=ball(s,a,d),*B=ball(s,b,e);
    for(int j=0;j<s->w;j++)if(D[j]&A[j]&B[j])return 1;
    return 0;
}
static int triangle(Data *s,int x,int y,int z,int d,int e,int f){
    U *D=dom(s,x),*E=dom(s,y),*F=dom(s,z),*A=s->scratch,*B=A+s->w;
    for(int i=0;i<s->w;i++)for(U v=D[i];v;v&=v-1){
        int a=(i<<6)+tz(v);
        U *u=ball(s,a,d),*w=ball(s,a,e);
        for(int k=0;k<s->w;k++){A[k]=u[k]&E[k];B[k]=w[k]&F[k];}
        int p,q;
        if(joint(s,A,B,f,&p,&q))return 1;
    }
    return 0;
}
static inline int testz(Data *s,int x,int a,int z,int dxz,Repair v,U *stat){
    int y=v.y,b=v.c,d=v.d;
    U target=s->Y[b];
    int dyz=pc(s->p[z].x^s->p[y].x);
    First *g=&s->first[z];
    stat[5]++;
    for(int i=1;i<g->n;i++){
        U c=s->Y[g->key[i]];
        if(pc(s->Y[a]^c)<=dxz&&pc(target^c)<=dyz){stat[6]++;return 1;}
    }
    int p=preferred(s,x),q=preferred(s,y),r=preferred(s,z);
    if(pc(s->Y[q]^s->Y[r])<=dyz && can3(s,x,q,d,r,dxz)){stat[7]++;return 1;}
    if(can3(s,z,a,dxz,b,dyz)){stat[8]++;return 1;}
    if(pc(s->Y[p]^s->Y[r])<=dxz && can3(s,y,p,d,r,dyz)){stat[9]++;return 1;}
    if(triangle(s,x,y,z,d,dxz,dyz)){stat[10]++;return 1;}
    return 0;
}
static U mix(U z){
    z^=z>>30;z*=UINT64_C(0xbf58476d1ce4e5b9);z^=z>>27;
    z*=UINT64_C(0x94d049bb133111eb);return z^(z>>31);
}
static int row(Data *s,int x,U *stat,int *failure){
    int k=0;
    U P=s->p[x].x,Q=s->p[x].b;
    for(int y=0;y<s->n;y++){
        int d=pc(P^s->p[y].x);
        if(pc(Q^s->p[y].b)<=d)continue;
        int a,b;
        int ok=x<y?repair(s,x,y,d,&a,&b):repair(s,y,x,d,&b,&a);
        if(!ok){failure[0]=x;failure[1]=y;return 2;}
        if(pc(s->Y[a]^s->Y[b])>d || !((dom(s,x)[a/64]>>(a%64))&1)
             || !((dom(s,y)[b/64]>>(b%64))&1))return -7;
        stat[11]^=mix(((U)x<<32)|y)^mix(((U)y<<32)|x);
        stat[12]^=mix(((U)x<<32)|a)^mix(((U)y<<32)|b);
        s->list[k++]=(Repair){a,y,b,d};
    }
    stat[0]=1;stat[1]=s->n-1;stat[2]=k;
    if(!k)return 0;
    qsort(s->list,k,sizeof(Repair),order);
    for(int i=0;i<k;){
        int a=s->list[i].a,j=i+1;
        while(j<k&&s->list[j].a==a)j++;
        stat[3]++;
        U h=s->Y[a];
        for(int z=0;z<s->n;z++){
            if(z==x)continue;
            int dxz=pc(P^s->p[z].x);
            if(pc(h^s->p[z].b)<=dxz)continue;
            stat[4]++;
            for(int r=i;r<j;r++){
                Repair v=s->list[r];if(v.y==z)continue;
                if(!testz(s,x,a,z,dxz,v,stat)){
                    failure[0]=x;failure[1]=v.y;failure[2]=z;return 3;
                }
            }
        }
        i=j;
    }
    if(stat[5]!=stat[6]+stat[7]+stat[8]+stat[9]+stat[10])return -8;
    return 0;
}
/* State is local to this object. Batches let the driver checkpoint between
   complete rows. A failed batch has no credit beyond its completed rows. */
API void *begin_triples(int n,int m,int t,U *X,U *Y,U *PX,U *PY,Wide *G,Wide *D,int *rc,int *fail){
    if(n<1||m<1||t<1||n>1000000||m>20000||t>16){*rc=-1;return NULL;}
    Data *s=calloc(1,sizeof(Data));
    *rc=s?build(s,n,m,t,X,Y,PX,PY,G,D,fail):-2;
    return s;
}
API int triple_rows(Data *s,int i,int stride,int count,U *rows,int *fail){
    for(int j=0;j<count;j++,i+=stride){
        if(i<0||i>=s->n)return -6;
        int rc=row(s,i,rows+(size_t)COLS*j,fail);
        if(rc)return rc;
    }
    return 0;
}
API void preferred_table(Data *s, uint16_t *target){
    for(int i=0;i<s->n;i++)target[i]=(uint16_t)preferred(s,i);
}
API void end_triples(Data *s){
    if(!s)return;
    free(s->p);free(s->allow);free(s->balls);free(s->first);free(s->list);free(s->scratch);free(s);
}
