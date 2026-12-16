/* Independent positive-vertex enumeration by elementary nonnegative
 * dependencies. No code or intermediate polyhedra from dd.c are used.
 * Generate circuits of the weighted degree equations by successive
 * row elimination, then add nonnegative slack variables for the cut rows.
 * x>=0 is intentionally OMITTED. Only the final open orthant is needed.
 *
 * Usage: circuits r k graph6-file vertices-file [limit]
 */
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
typedef uint32_t Set;
typedef uint64_t Wide;
typedef int64_t Z;
enum {VN=21, ED=31, LIMIT=10000000};
static int indexG=-1,r,k,m;
#define check(x) do{if(!(x)){fprintf(stderr,"circuit verifier failure on graph %d, line %d: %s\n",indexG,__LINE__,#x);exit(1);}}while(0)
static Set E[VN],N[VN];
static int degree[VN],totalRows,numVars;
static Set *shore;
static int count(Set b){return __builtin_popcount(b);}
static Set bit(int a){return UINT32_C(1)<<a;}
static Z divisor(Z a,Z b){while(b){Z rem=a%b;a=b;b=rem;}return a;}
static int maxSites,maxCount,maxCoefficient;
static uint64_t made,opposite,checked,total;

typedef struct{
    Wide positive[2];
    int32_t y[ED+1]; /* y_e = z - x_e, then z */
} Vector;
typedef struct{
    Vector *vs;
    int size,capacity;
} Family;
static Family current,after;
static Vector *push(Family *q){
    if(q->size==q->capacity){
        check(q->capacity<1000000);
        q->capacity=q->capacity*2+80;
        q->vs=realloc(q->vs,sizeof(Vector)*(size_t)q->capacity);
        check(q->vs);
    }
    return q->vs+q->size++;
}
static int64_t *dot;
static int *plus,*minus;
static int reserved;
static void initial(void){
    current.size=0;
    totalRows=0;numVars=m+1;
    for(int e=0;e<numVars;e++){
        Vector *u=push(&current);
        memset(u,0,sizeof(*u));
        u->y[e]=1;u->positive[0]=UINT64_C(1)<<e;
    }
}
static void intersect(Set T,int cost,int addSlack){
    /* Equality sum y_e = cost z on the support T. A nonnegative
     * slack, if present, lies on the left. */
    int d=current.size;
    if(reserved<d){
        reserved=d*2;
        dot=realloc(dot,(size_t)reserved*sizeof(*dot));
        plus=realloc(plus,(size_t)reserved*sizeof(*plus));
        minus=realloc(minus,(size_t)reserved*sizeof(*minus));
        check(dot&&plus&&minus);
    }
    int np=0,nm=0;
    for(int a=0;a<d;a++){
        Vector *v=current.vs+a;
        Z D=-(Z)cost*v->y[m];
        for(Set U=T;U;U&=U-1)D+=v->y[__builtin_ctz(U)];
        dot[a]=D;
        if(D>0)plus[np++]=a;
        if(D<0)minus[nm++]=a;
    }
    if(!np&&addSlack)return; /* redundant */
    Wide s0=0,s1=0;
    if(addSlack){
        check(numVars<128);
        if(numVars<64)s0=UINT64_C(1)<<numVars;
        else s1=UINT64_C(1)<<(numVars-64);
        ++numVars;
        if(numVars>maxSites)maxSites=numVars;
    }
    after.size=0;
    for(int a=0;a<d;a++){
        if(!dot[a])*push(&after)=current.vs[a];
        else if(addSlack&&dot[a]<0){
            Vector *v=push(&after);*v=current.vs[a];
            v->positive[0]|=s0;v->positive[1]|=s1;
        }
    }
    /* Two supports give a minimal dependence after the new row
     * exactly when their union has old nullity two. Any third old
     * positive circuit confined to this union disproves that condition. */
    for(int a=0;a<np;a++)for(int b=0;b<nm;b++){
        opposite++;
        int j=plus[a],h=minus[b];
        Vector *u=current.vs+j,*v=current.vs+h;
        Wide lo=u->positive[0]|v->positive[0],hi=u->positive[1]|v->positive[1];
        if(__builtin_popcountll(lo)+__builtin_popcountll(hi)>totalRows+2)continue;
        int found=0;
        for(int i=0;i<d;i++){
            Vector *w=current.vs+i;
            checked++;
            if(!(w->positive[0]&~lo)&&!(w->positive[1]&~hi)&&i!=j&&i!=h){
                found=1;break;
            }
        }
        if(found)continue;
        Vector *w=push(&after);
        w->positive[0]=lo;w->positive[1]=hi;
        Z vals[ED+1],g=0;
        for(int e=0;e<=m;e++){
            vals[e]=v->y[e]*dot[j]-u->y[e]*dot[h];
            if(g!=1)g=divisor(g,vals[e]);
        }
        check(g>0);
        for(int e=0;e<=m;e++){
            Z q=vals[e]/g;
            check(0<=q&&q<=LIMIT);
            w->y[e]=(int32_t)q;
            if(q>maxCoefficient)maxCoefficient=(int)q;
        }
        made++;
    }
    totalRows++;
    Family temp=current;current=after;after=temp;
    if(current.size>maxCount)maxCount=current.size;
}

static int compare(const void *p,const void *q){
    return memcmp(p,q,sizeof(int32_t)*(m+1));
}
typedef struct {int32_t value[ED+1];} Point;
static Point *gen,*expected;
static int allocation=0;
static int indexV,token;
static FILE *previous;
static void graph(char *str){
    check(*str==63+r);
    int length=(r*(r-1)/2+5)/6;
    check((int)strcspn(str,"\r\n")==length+1);
    memset(E,0,sizeof(E));memset(N,0,sizeof(N));
    int u=0,v=1,e=0;
    for(int q=1;q<=length;q++){
        int f=str[q]-63;
        check(f>=0&&f<64);
        for(int t=32;t;t>>=1){
            if(f&t){
                check(e<m&&u<v&&v<r);
                E[u]|=bit(e);E[v]|=bit(e);N[u]|=bit(v);N[v]|=bit(u);e++;
            }
            if(++u==v){u=0;v++;}
        }
    }
    check(e==m);
    for(int i=0;i<r;i++){
        degree[i]=count(N[i]);check(degree[i]>=3&&count(E[i])==degree[i]);
    }
}
static void verify(void){
    initial();
    Set S=0;
    /* A greedy order keeps the frontier narrow. All r equations
       are applied, including redundant ones. */
    for(int i=0;i<r&&current.size;i++){
        int selected=-1,best=-999;
        for(Set rem=(bit(r)-1)^S;rem;rem&=rem-1){
            int v=__builtin_ctz(rem),score=count(S&N[v])*3-degree[v];
            if(score>=best){best=score;selected=v;}
        }
        S|=bit(selected);
        intersect(E[selected],degree[selected]-2,0);
    }
    /* Traverse shores by integer index, omitting the first vertex.
     * The crossing edge set is built by deleting the lowest set bit. */
    shore[0]=0;
    for(Set h=1;current.size&&h<bit(r-1);h++){
        Set t=shore[h&(h-1)]^E[__builtin_ctz(h)+1];shore[h]=t;
        int out=count(t);
        if(out>=k+2)continue;
        int v=r;
        while(v>0&&count(E[v-1]&t)<=degree[v-1]-2)--v;
        if(v)continue;
        intersect(t,out-2,1);
    }
    int n=current.size;
    if(n>=allocation){
        allocation=2*n+16;
        gen=realloc(gen,sizeof(Point)*(size_t)allocation);
        expected=realloc(expected,sizeof(Point)*(size_t)allocation);
        check(gen&&expected);
    }
    int written=0;
    for(int a=0;a<n;a++){
        int32_t *y=current.vs[a].y;
        int z=y[m];check(z>0);
        int e=0;
        while(e<m&&y[e]<z)e++;
        if(e!=m)continue;
        int32_t *val=gen[written++].value;
        val[0]=z;
        for(int j=0;j<m;j++)val[j+1]=z-y[j];
    }
    int num=0;
    while(token==1&&indexV==indexG){
        check(num<written);
        for(int j=0;j<=m;j++)check(fscanf(previous,"%d",&expected[num].value[j])==1);
        num++;
        token=fscanf(previous,"%d",&indexV);
    }
    check(num==written&&(token==EOF||(token==1&&indexV>indexG)));
    if(num){
        qsort(gen,num,sizeof(Point),compare);
        qsort(expected,num,sizeof(Point),compare);
        for(int j=0;j<num;j++){
            check(!compare(&gen[j],&expected[j]));
            check(!j||compare(&gen[j],&gen[j-1]));
        }
    }
    total+=num;
}
int main(int argc,char**argv){
    check(argc==5||argc==6);
    r=atoi(argv[1]);k=atoi(argv[2]);m=r+k;
    check(r>=6&&r<=VN&&k>=3&&m<=ED);
    FILE *input=fopen(argv[3],"rb");
    previous=fopen(argv[4],"rb");check(input&&previous);
    token=fscanf(previous,"%d",&indexV);
    shore=calloc(bit(r-1),sizeof(Set));check(shore);
    int limit=argc==6?atoi(argv[5]):100000000;
    clock_t started=clock();
    char line[256];
    for(indexG=0;indexG<limit&&fgets(line,sizeof(line),input);indexG++){
        graph(line);verify();
    }
    if(argc==5)check(feof(input)&&!ferror(input)&&indexG>0&&token==EOF&&feof(previous)&&!ferror(previous));
    printf("%s n=%d k=%d graphs=%d full=%"PRIu64" peaklaws=%d maxcoordinates=%d maxentry=%d trials=%"PRIu64" scans=%"PRIu64" generated=%"PRIu64" seconds=%.3f\n",
        argc==5?"CIRCUITS_OK":"PREFIX",r,k,indexG,total,maxCount,maxSites,maxCoefficient,opposite,checked,made,(double)(clock()-started)/CLOCKS_PER_SEC);
    check(fclose(previous)==0&&fclose(input)==0);
    free(shore);free(current.vs);free(after.vs);free(dot);free(plus);free(minus);free(expected);free(gen);
    return 0;
}
