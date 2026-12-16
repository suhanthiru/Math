/* Exploratory pricing oracle for one-generation color requests.
   Generates numerical adversarial inputs only. Uses no input files.
   Capacities have been multiplied by 2. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#ifndef SIDE
#define SIDE 0
#endif
#if SIDE
#define R 46
#define NC 2150
#define VAR 22
#else
#define R 14
#define NC 520
#define VAR 18
#endif
#define EPS 1.0e-8
#define EXPENSIVE 1000
#define NN 2080
typedef struct { int mask[2],h,price,who; } state;
static state classes[NC];
static int nclass,ns,rep[NN],sidx[NN];
static signed char ev[NN][256];
static double core[R][NC],tab[R+1][NC];
static int nb[NC],bas[R],cnt,gap ,val[NC],choice[NC];

static uint32_t seed=59069;
static uint32_t next(void){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
static int b(int k,int t){return k>>t&1;}
static void init(void){
    /* Old tag colors and total colors. Each side sees H0 H1 X, where
       X is the total on row 1. Either use of the other two colors can
       be interchanged. */
    for(int r=0;r<4096;++r){
        int sw=0,x[2],h[2][2],m[2]={0,0};
        for(int a=0;a<6;a++){
            int v=r>>(2*a)&3;
            if(!sw&&(v==1||v==2))sw=v;
        }
        if(sw==2)continue;
        for(int a=0;a<2;a++){
            int z=r>>(6*a);
            x[a]=z&3;
            for(int t=0;t<2;t++){
                int g=x[a]^(t?0:3),u=h[a][t]=z>>(2+2*t)&3;
                int tag=u!=0;
                m[a]|=(tag+2*((g^u)!=0))<<(2*t);
            }
        }
        int req=(x[0]==3||x[1]==3),c=0;
        if(SIDE)c=nclass;
        else while(c<nclass&&(classes[c].mask[0]!=m[0]||classes[c].mask[1]!=m[1]||classes[c].h!=req))c++;
        if(c==nclass){
            state z={{m[0],m[1]},req,0,0};
            classes[nclass++]=z;
            if(nclass>=NC-24)abort();
        }
        if(ns>=NN)abort();
        rep[ns]=r;sidx[ns]=c;
        for(int i=0;i<16;i++)for(int j=0;j<16;j++){
            int e=0;
            for(int a=0;a<2;a++){
                int f=3^x[a]^b(i,a)^(2*b(j,a));
                if(!f){e=-1;break;}
                for(int t=0;t<2;t++){
                    int k=h[a][t];
                    if(b(i,a)!=t&&b(i,2+a))k^=1;
                    if(b(j,a)!=t&&b(j,2+a))k^=2;
                    if(k==f)e|=1<<a;
                }
            }
            ev[ns][16*i+j]=(signed char)e;
        }
        ns++;
    }
    if(ns!=NN)abort();
    for(int c=0;c<nclass;c++){
        core[0][c]=1;core[1][c]=-2;core[2][c]=2;
        core[3][c]=core[4][c]=-1;
        for(int a=0;a<2;a++)for(int t=0;t<2;t++){
            int w=classes[c].mask[a]>>(2*t);
            core[5+2*a+t][c]=b(w,0)+b(w,1);
            core[10+2*a+t][c]=b(w,0);
        }
        core[9][c]=classes[c].h;
    }
    for(int y=0;y<16;y++){
        int c=y+nclass;
        core[1][c]=1;core[2][c]=-1;
        for(int a=0;a<2;a++){
            core[3+a][c]=b(y,a);
            core[5+2*a+b(y,a)][c]=-1;
            core[10+2*a+1-b(y,a)][c]=b(y,2+a);
        }
        core[9][c]=-(!!(y&3));
    }
    for(int a=0;a<2;a++)for(int t=0;t<2;t++)core[10+2*a+t][nclass+16+a]=-1;
#if SIDE
    for(int a=0;a<2;a++){
        for(int c=0;c<nclass;c++){
            int r=rep[c]>>(6*a),cols[4];
            for(int t=0;t<2;t++){
                int g=(r&3)^(t?0:3),h=r>>(2+2*t)&3;
                cols[2*t]=g^h;cols[2*t+1]=h;
                core[5+2*a+t][c]=((g^h)!=0);
                core[10+2*a+t][c]=0;
                core[14+2*a+t][c]=(h!=0);
            }
            if(SIDE>>a&1)for(int mask=1;mask<15;mask++){
                int v=0;
                for(int i=0;i<4;i++)if(b(mask,i))v^=cols[i];
                core[17+14*a+mask][c]=(v==3)?2:0;
            }
        }
        for(int t=0;t<2;t++){
            int y=nclass+18+2*a+t;
            core[5+2*a+t][y]=core[10+2*a+t][y]=1;
            core[14+2*a+t][y]=-1;
            if(SIDE>>a&1)for(int mask=1;mask<15;mask++){
                int eq=17+14*a+mask;
                core[eq][y]=b(mask,2*t)-b(mask,2*t+1);
                if(b(mask,2*t))for(int j=0;j<16;j++)if(b(j,a)==t)core[eq][nclass+j]=-1;
            }
        }
    }
#endif
}
static void pivot(int v,int w,int n){
    int temp=nb[w];nb[w]=bas[v];bas[v]=temp;
    double z=1/tab[v][w];
    for(int k=0;k<=n;k++)tab[v][k]*=z;
    tab[v][w]=z;
    for(int i=0;i<=R;i++)if(i!=v){
        double l=tab[i][w];if(fabs(l)<1e-13)continue;
        for(int j=0;j<=n;j++)tab[i][j]-=l*tab[v][j];
        tab[i][w]=-l*z;
    }
}
static double test(int *prices,int verbose){
    int vals[4]={0,prices[16],prices[17],prices[16]+prices[17]};
    int ar[256],sv[256],na=0;
    for(int c=0;c<nclass;c++)val[c]=-1;
    for(int i=0;i<16;i++)if(prices[i]<EXPENSIVE)for(int j=0;j<16;j++)if(prices[j]<EXPENSIVE){
        ar[na]=16*i+j;sv[na++]=prices[i]+(i==j?0:prices[j]);
    }
    for(int z=0;z<ns;z++){
        int best=100000;
        for(int t=0;t<na;t++){
            int e=ev[z][ar[t]];
            if(e<0)continue;
            int a=sv[t]+vals[e];if(a<best)best=a;
            if(!best)break;
        }
        int c=sidx[z];
        if(best!=100000&&best>val[c]){val[c]=best;choice[c]=rep[z];}
    }
    int n=0;
    for(int c=0;c<nclass+VAR;c++){
        if(c<nclass?val[c]<0:(c<nclass+18 && prices[c-nclass]>=EXPENSIVE))continue;
        nb[n]=c;
        for(int i=0;i<R;i++)tab[i][n]=core[i][c];
        tab[R][n]=c<nclass?-val[c]:(c<nclass+18?prices[c-nclass]:0);
        n++;
    }
    for(int i=0;i<R;i++){bas[i]=NC+i;tab[i][n]=i==0;}
    tab[R][n]=0;
    int iter;
    for(iter=0;iter<1000;iter++){
        int w=-1;
        for(int j=0;j<n;j++)if(tab[R][j]<-EPS&&(w<0||(iter>35?nb[j]<nb[w]:tab[R][j]<tab[R][w]-EPS)))w=j;
        if(w<0)break;
        int v=-1;
        for(int i=0;i<R;i++)if(tab[i][w]>EPS){
            if(v<0){v=i;continue;}
            double cmp=tab[i][n]*tab[v][w]-tab[v][n]*tab[i][w];
            if(cmp<-EPS||(fabs(cmp)<EPS&&bas[i]<bas[v]))v=i;
        }
        if(v<0){printf("unbounded\n");abort();}
        pivot(v,w,n);
    }
    if(iter>=1000)abort();
    double ans=tab[R][n];
    if(verbose){
        printf("DUAL #%d =",cnt);
        for(int j=0;j<18;j++)printf(" %d",prices[j]);
        printf(" optimum %.9f\n",ans);
        for(int v=0;v<R;v++){
            int y=bas[v];if(y>=nclass+VAR||tab[v][n]<EPS)continue;
            if(y<nclass){
                int r=choice[y];
                printf(" old ");
                for(int a=0;a<2;a++)printf("%d%d%d",(r>>(6*a))&3,(r>>(6*a+2))&3,(r>>(6*a+4))&3);
                printf(" min %d",val[y]);
            }
            else printf(" cap%d",y-nclass);
            printf(" mass %.9f\n",tab[v][n]);
        }
        fflush(stdout);
    }
    return ans;
}
int main(int argc,char **argv){
    int max=argc>1?atoi(argv[1]):10000;
    if(argc>2)seed=atoi(argv[2]);
    init();
    printf("types %d colors %d\n",nclass,ns);
    fflush(stdout);
    clock_t t=clock();
    double peak=0;
    for(cnt=0;cnt<max;cnt++){
        int p[18];
        if(argc>3){
            int support=cnt/3+1;
            if(support>=65536)break;
            for(int i=0;i<16;i++)p[i]=(support>>i&1)?0:EXPENSIVE;
            p[16]=cnt%3!=0;p[17]=cnt%3!=1;
        }else{
            int k=2+next()%5;
            for(int i=0;i<16;i++)p[i]=EXPENSIVE;
            for(int j=0;j<k;j++){int pos=next()%16;p[pos]=next()%5;}
            p[16]=next()%5;p[17]=next()%5;
        }
        double z=test(p,0);
        if(z>1.e-6){
            gap++;
            if(z>peak+1.e-6||gap<5){test(p,1);if(z>peak)peak=z;}
        }
        if(cnt%10000==9999)printf("at %d failures %d seconds %.2f\n",cnt+1,gap,(double)(clock()-t)/CLOCKS_PER_SEC),fflush(stdout);
    }
    printf("PROBE tries=%d failed=%d max=%.8f time=%.2f\n",cnt,gap,peak,(double)(clock()-t)/CLOCKS_PER_SEC);
    return 0;
}
