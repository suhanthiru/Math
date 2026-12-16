/* Search for small parity strategies at order five. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
#include <time.h>
#include <string.h>
#define N 5
#define T 1023
#define UNIT 341
#define ALL 31
#define CHECK(e) do{if(!(e)){fprintf(stderr,"line=%d\n",__LINE__);exit(2);}}while(0)
typedef struct {unsigned short v[N];} side;
static int ns,nk;
static side S[2000000],K[4000000];
static int pc[1024],act[1024],subset[16],sm[32],ms;
static uint32_t rng=24660501;
static uint32_t rand32(void){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
static int rnd(int q){return rand32()%q;}
static void gen(int t,side x){
    if(t==N){
        CHECK(nk<4000000);
        K[nk++]=x;
        return;
    }
    for(int i=0;i<N;i++)if(pc[act[x.v[i]]]<2)
    for(int j=0;j<N;j++)if(pc[act[x.v[j]]]<2){
        side y=x;y.v[i]|=1<<(2*t);y.v[j]|=2<<(2*t);gen(t+1,y);
    }
}
static void init(void){
    int pool[1024],len=0;
    for(int i=0;i<1024;i++){
        pc[i]=pc[i>>1]+(i&1);
        act[i]=2*act[i>>2]+((i&3)!=0);
    }
    for(int i=0;i<1024;i++)if(pc[act[i]]<=2)pool[len++]=i;
    for(int a=0;a<len;a++)for(int b=a;b<len;b++)for(int c=b;c<len;c++)
    for(int d=c;d<len;d++){
        int e=T^pool[a]^pool[b]^pool[c]^pool[d];
        if(e<pool[d]||pc[act[e]]>2)continue;
        CHECK(ns<2000000);S[ns++]=(side){{pool[a],pool[b],pool[c],pool[d],e}};
    }
    gen(0,(side){{0}});
    for(int k=nk-1;k>=1;k--){int r=rnd(k+1);side y=K[k];K[k]=K[r];K[r]=y;}
    for(int k=1;k<=2;k++)for(int i=1;i<32;i++)if(pc[i]==k){
        sm[i]=++ms;subset[ms]=i;
    }
    printf("sides=%d cand=%d\n",ns,nk);fflush(stdout);
}
static int sum(side x,int u){
    int t=0;
    for(int i=0;i<N;i++)if(u>>i&1)t^=x.v[i];return t;
}
static int good(side x,int t,int kind){
    for(int i=0;i<N;i++)if(pc[act[t^x.v[i]]]<4)return 0;
    if(kind>0)for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(pc[act[t^x.v[i]^x.v[j]]]<3)return 0;
    return 1;
}
static int acceptable(side x,side y,int a,int b,int kind,int new){
    (void)new;
    int t=sum(x,31);
    if(act[t]!=31)return 0;
    if(!a){
        if(!good(x,t,0)&&!good(y,t,0))return 0;
        if(good(x,t,0)&&good(y,t,0))return 1;
        if(!good(x,t,0)){side z=x;x=y;y=z;}
        if(kind==1)return good(x,t,1);
        for(int i=0;i<5;i++)for(int j=0;j<i;j++){
            int m=act[t^x.v[i]^x.v[j]];
            if(pc[m]>2)continue;
            for(int w=0;w<5;w++){
                int k=act[y.v[w]^t];
                if(pc[k]==3&&(!(m&~k)||kind==2))return 0;
            }
        }
        return 1;
    }
    int r=act[sum(x,a)^t],s=act[sum(y,b)^t];
    if(pc[a]+pc[b]==3&&pc[r&s]==1){
        if(pc[a]==1){side z=x;x=y;y=z;a=b;s=r;}
        int h=a&(a-1);
        if(pc[s]==3&& (act[x.v[__builtin_ctz(a)]]& act[x.v[__builtin_ctz(h)]]))return 0;
    }
    return pc[r&s]>=((pc[a]+pc[b]==2)?3:1);
}
static int child(side x,side k,int I,int A,int i,int j,int kind){
    side u,v;
    int a=0,b=5-pc[I],c=0;
    for(int f=0;f<5;f++){
        if(I>>f&1)v.v[b++]=x.v[f];else u.v[a++]=x.v[f];
    }
    for(int f=0;f<5;f++){
        if(A>>f&1)u.v[a++]=k.v[f];else v.v[c++]=k.v[f];
    }
    return acceptable(u,v,i,j,kind,1);
}
static void show(side x){for(int i=0;i<N;i++)printf(" %03x",x.v[i]);}
static int random_test(int n,int kind,int verbose){
    uint64_t seen=0;
    int attempts=0,fail=0;
    clock_t start=clock();
    while(attempts<n){
        side l=S[rnd(ns)],r=S[rnd(ns)];
        int I=subset[1+rnd(15)],J=subset[1+rnd(15)];
        int h=pc[I]<pc[J]?pc[I]:pc[J];
        int u=rnd(1+h),A=(1<<pc[I])-1,B=(1<<u)-1+(32-(32>>(pc[J]-u)));
        int need=u>0&&pc[A|B]<=2;
        if(!acceptable(l,r,need?I:0,need?J:0,kind,0))continue;
        int i=0,j=0,a=0,b=0;
        int L=rnd(4),R=rnd(4);
        if(L){i=subset[1+rnd(L==3?15:5)];j=subset[1+rnd(L==3?15:5)];}
        if(R){a=subset[1+rnd(R==3?15:5)];b=subset[1+rnd(R==3?15:5)];}
        int k=0;
        while(k<nk&&!(child(l,K[k],I,A,i,j,kind)&&child(r,K[k],J,B,a,b,kind)))k++;
        attempts++;seen+=k+1;
        if(k==nk){
            if(++fail<=verbose){printf("FAIL ");show(l);show(r);printf(" IAJB %x %x %x %x future %x %x %x %x\n",I,A,J,B,i,j,a,b);fflush(stdout);}
            if(fail>=100)break;
        }
        if(attempts%1000000==0){printf("trials=%d fail=%d seen=%"PRIu64" sec=%.2f\n",attempts,fail,seen,(double)(clock()-start)/CLOCKS_PER_SEC);fflush(stdout);}
    }
    printf("FIVE_TEST kind=%d trials=%d fail=%d seen=%"PRIu64" sec=%.2f\n",kind,attempts,fail,seen,(double)(clock()-start)/CLOCKS_PER_SEC);
    return fail;
}
int main(int argc,char **argv){
    init();
    int n=argc>1?atoi(argv[1]):500000;
    if(argc>2)random_test(n,atoi(argv[2]),30);
    else for(int kind=-1;kind<=1;kind++)random_test(n,kind,4);
    return 0;
}
