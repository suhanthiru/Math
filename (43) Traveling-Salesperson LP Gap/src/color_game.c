/* Closed sets of boundary patterns for q blocks of three walks.
   Build with -DQ=3 or -DQ=4. Each label is active in at most two blocks.
   Rows of the table describe one side (q labels) of a pending boundary.
   This generator uses symmetry under the block permutations and the
   interchange of colors 1 and 2 separately in each block. A standalone
   verifier can test closure without trusting the elimination algorithm. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#ifndef Q
#define Q 4
#endif
#if Q!=4 && Q!=3
#error Q must be 3 or 4
#endif
#define ENSURE(x) do{if(!(x)){fprintf(stderr,"error line %d\n",__LINE__);exit(1);}}while(0)
typedef uint8_t byte;
enum {T=(1<<(2*Q))-1, S=3200, M=11, K=700, H=16384};
typedef struct {byte v[Q];} side;
static side sides[S],temp;
static int count, kcnt, K_index[K], active[256];
static uint32_t keys[H]; static int vals[H];
static byte norm[256][256], bit[16];
static int nset[M], marks[M], masks[3][6], L[3], nm;
static byte combo[3][3][64][64];
static byte choice[S][M][K];
static int permid[Q][S],orbit[S*S],queue[S*S];
static int *rep,orbits;
static byte win[S*S],prev[S*S];
static int init;
static uint32_t code(side a){
    uint32_t v=0;
    for(int i=0;i<Q;++i)v=(v<<8)|a.v[i];
    return v;
}
static side order(side a){
    for(int i=1;i<Q;i++)for(int j=i;j>0 && a.v[j-1]>a.v[j];--j){
        byte h=a.v[j-1];a.v[j-1]=a.v[j];a.v[j]=h;
    }
    return a;
}
static int location(uint32_t key){
    unsigned b=(key*2654435761U)>>(32-14);
    while(vals[b] && keys[b]!=key)b=(b+1)&(H-1);
    return b;
}
static int id(side a){
    int j=vals[location(code(order(a)))];
    ENSURE(j>0 && j<=count);
    return j-1;
}
static void gen(int i,int lower,int s){
    if(i==Q){
        if(s!=T)return;
        int use=1;
        for(int j=0;j<Q;j++){
            int d=0;
            for(int h=0;h<Q;h++)d+=!!((temp.v[h]>>(2*j))&3);
            if(d>2)use=0;
        }
        ENSURE(count<S && kcnt<K);
        uint32_t key=code(temp);int b=location(key);
        ENSURE(!vals[b]);vals[b]=count+1;keys[b]=key;
        if(use)K_index[kcnt++]=count;
        sides[count++]=temp;
        return;
    }
    for(int a=lower;a<=T;a++)if(active[a]<=2){
        temp.v[i]=a;gen(i+1,a,s^a);
    }
}
static void setup(void){
    for(int i=0;i<16;i++)bit[i]=__builtin_popcount(i);
    for(int t=0;t<=T;t++){
        for(int j=0;j<Q;j++)active[t]+=!!((t>>(2*j))&3);
        for(int x=0;x<=T;x++){
            int y=0;
            for(int j=0;j<Q;j++){
                int v=(x>>(2*j))&3,u=(t>>(2*j))&3;
                y|=(v==3?u:v==u?3:v)<<(2*j);
            }
            norm[t][x]=y;
        }
    }
    gen(0,0,0);
    for(int a=0;a<(1<<Q);a++)if(bit[a]<=Q/2){
        int w=bit[a];masks[w][L[w]++]=a;nset[nm]=w;marks[nm++]=a;
    }
    for(int i=0;i<=Q/2;i++)for(int j=0;j<=Q/2;j++){
        for(int a=0;a<(1<<L[i]);a++)for(int b=0;b<(1<<L[j]);b++)
            for(int r=0;r<L[i];r++)if(a>>r&1)
                for(int s=0;s<L[j];s++)if(b>>s&1)
                    combo[i][j][a][b]|=1<<bit[masks[i][r]&masks[j][s]];
    }
    side p;
    for(int j=0;j<Q;j++)p.v[j]=3<<(2*j);
    init=id(p)*(count+1);
    printf("Q=%d sides=%d internal=%d init=%d\n",Q,count,kcnt,init);
}
/* Orbit enumeration by generators, independent of the fixed point. */
static void group(void){
    for(int j=0;j<Q;j++)for(int i=0;i<count;i++){
        side b=sides[i];
        for(int k=0;k<Q;k++){
            int e=b.v[k];
            if(!j){
                if((e&3)==1 || (e&3)==2)e^=3;
            }else{
                int x=2*j,y=x-2,z=((e>>x)^(e>>y))&3;
                e^=(z<<x)|(z<<y);
            }
            b.v[k]=e;
        }
        permid[j][i]=id(b);
    }
    int n=count*count;rep=calloc(n,sizeof(int));ENSURE(rep);
    for(int u=0;u<n;u++)if(!orbit[u]){
        rep[++orbits]=u;orbit[u]=orbits;queue[0]=u;int m=1;
        for(int l=0;l<m;l++){
            int a=queue[l]/count,b=queue[l]%count;
            for(int j=0;j<=Q;j++){
                int t=j==Q?b*count+a:permid[j][a]*count+permid[j][b];
                if(!orbit[t]){orbit[t]=orbits;queue[m++]=t;}
                else ENSURE(orbit[t]==orbits);
            }
        }
    }
    printf("orbits=%d\n",orbits);
}
static inline int good(side a,side b,int x,int y){
    int t=0;
    while(x){
        int i=__builtin_ctz((unsigned)x),j=__builtin_ctz((unsigned)y);
        byte c=a.v[i];a.v[i]=b.v[j];b.v[j]=c;
        x&=x-1;y&=y-1;
    }
    for(int i=0;i<Q;i++)t^=a.v[i];
    if(active[t]<Q)return 0;
    for(int i=0;i<Q;i++){
        a.v[i]=norm[t][a.v[i]];
        b.v[i]=norm[t][b.v[i]];
    }
    return prev[id(a)*count+id(b)];
}
static void extensions(void){
    for(int i=0;i<count;i++)for(int j=0;j<nm;j++){
        int z=nset[j];
        for(int k=0;k<kcnt;k++){
            int mask=0;
            for(int h=0;h<L[z];h++)
                if(good(sides[i],sides[K_index[k]],marks[j],masks[z][h]))
                    mask|=1<<h;
            choice[i][j][k]=mask;
        }
    }
}
static int survives(int a,int b){
    for(int i=0;i<nm;i++)for(int j=0;j<nm;j++){
        int s=nset[i],t=nset[j];
        int goal=(1<<((s<t?s:t)+1))-1;
        const byte *x=choice[a][i],*y=choice[b][j];
        int cur=0;
        for(int k=0;k<kcnt;k++){
            cur |= combo[s][t][x[k]][y[k]];
            if(cur==goal)break;
        }
        if(cur!=goal)return 0;
    }
    return 1;
}
int main(int argc,char **argv){
    ENSURE(argc==2);
    clock_t start=clock();
    setup();group();
    int n=count*count;
    memset(win,1,n);
    for(int round=1;;round++){
        memcpy(prev,win,n);
        extensions();
        int alive=0,classes=0,removed=0;
        for(int i=1;i<=orbits;i++){
            int u=rep[i];
            if(win[u]&&!survives(u/count,u%count))win[u]=0;
            classes+=win[u];
        }
        for(int i=0;i<n;i++){
            win[i]=win[rep[orbit[i]]];
            alive+=win[i];removed+=prev[i]-win[i];
        }
        printf("round=%d alive=%d orbits=%d removed=%d root=%d elapsed=%.3f\n",
               round,alive,classes,removed,win[init],(double)(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
        if(!removed||!win[init])break;
    }
    FILE *O=fopen(argv[1],"wb");ENSURE(O);
    for(int i=0;i<count;i++){
        for(int j=0;j<Q;j++)fprintf(O,"%d ",sides[i].v[j]);
        for(int j=0;j<count;j++)putc('0'+win[i*count+j],O);
        putc('\n',O);
    }
    ENSURE(!fclose(O));free(rep);
    return win[init]?0:2;
}
