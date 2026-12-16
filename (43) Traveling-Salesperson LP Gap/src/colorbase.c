/* Find six complementary factors on a quartic center after at most
 * one smoothing. Read graph6 and emit binary witnesses for check_color.
 * A zero type denotes a proper four-coloring. For type w+1 give two
 * color strings with different paired defects at the same vertex w.
 * 254 = unresolved by this heuristic. 255 = explicit small cut.
 * Bit order is independent of native endian.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
#define MAXN 20
#define MM (2*MAXN)
typedef uint64_t set;
typedef uint32_t vset;
#define E(x) (UINT64_C(1)<<(x))
#define V(x) (UINT32_C(1)<<(x))
static int low(set s){return __builtin_ctzll(s);}
static int card(set s){return __builtin_popcountll(s);}
static int n,m,step,bytes;
static uint64_t number;
#define demand(p) do{if(!(p)){fprintf(stderr,"colorbase line %d record %"PRIu64" failed %s\n",__LINE__,number,#p);exit(2);}}while(0)
static int A[MM],B[MM],U[MM],W[MM]; /* input, smoothed */
static set inc[MAXN],st[MAXN],conf[MM],use;
static int smooth,port[2],twin[2];
static vset universe,adj[MAXN];
static unsigned char data[2*MM+12],*where;
static uint64_t probes,candidates,late,tree_fail,skips;
static int budget;

static void readGraph(char *s){
    demand(*s==63+n);
    memset(inc,0,sizeof(inc));memset(adj,0,sizeof(adj));
    int h=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        int b=j*(j-1)/2+i;
        if((s[1+b/6]-63)&(32>>(b%6))){
            demand(h<m);
            A[h]=i;B[h]=j;inc[i]|=E(h);inc[j]|=E(h);
            adj[i]|=V(j);adj[j]|=V(i);h++;
        }
    }
    demand(h==m);
    for(int i=0;i<n;i++)demand(card(inc[i])==4);
}

static void build(int w,int d){
    memcpy(st,inc,sizeof(inc));memcpy(U,A,sizeof(A));memcpy(W,B,sizeof(B));
    smooth=w;universe=V(n)-1;use=E(m)-1;
    if(w>=0){
        int T[4];set J=inc[w];st[w]=0;
        universe^=V(w);
        for(int i=0;i<4;i++){T[i]=low(J);J&=J-1;}
        int swap=T[1];T[1]=T[d+1];T[d+1]=swap;
        for(int i=0;i<2;i++){
            int a=port[i]=T[2*i],b=twin[i]=T[2*i+1];
            U[a]=A[a]^B[a]^w;W[a]=A[b]^B[b]^w;
            st[W[a]]^=E(a)|E(b);
            use^=E(b);
        }
    }
    for(set R=use;R;R&=R-1){
        int e=low(R);conf[e]=st[U[e]]|st[W[e]];
    }
}

static int valid(set F){
    /* Each color pair is a 2-factor. Contract it and ask for six
       spanning trees by checking all partitions of the cycles. */
    set D[12],boundary[1024];
    vset unvisited=universe;
    int r=0;
    while(unvisited){
        int i=low(unvisited);
        set cut=0,prev=0;
        do {
            unvisited^=V(i);cut^=st[i];
            int e=low((F&st[i])^prev);
            prev=E(e);i^=U[e]^W[e];
        }while(unvisited&V(i));
        if(!cut)return r==0&&!unvisited;
        if(card(cut)<6)return 0;
        D[r++]=cut;
    }
    if(r<=2)return 1;
    if(r==3)return card(D[0])+card(D[1])+card(D[2])>=24;
    int dp[1024];boundary[0]=0;
    for(int s=1;s<(1<<r);s++){
        boundary[s]=boundary[s&(s-1)]^D[low(s)];
        dp[s]=12-card(boundary[s]);
        for(int t=s&(s-1);t;t=(t-1)&s){
            int z=dp[t]+dp[s^t];
            if(z>dp[s])dp[s]=z;
        }
    }
    return dp[(1<<r)-1]==12;
}
static int emit(set a,set b,set c,set d){
    candidates++;
    set F[4]={a,b,c,d};
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)
        if(!valid(F[i]|F[j])){tree_fail++;return 0;}
    if(smooth>=0)for(int j=0;j<2;j++)F[j]|=E(twin[j]);
    memset(where,0,bytes);
    for(int j=1;j<=3;j++)for(set T=F[j];T;T&=T-1){
        int e=low(T);where[e/4]|=(unsigned char)(j<<(2*(e%4)));
    }
    return 1;
}

/* A_i are edges whose end vertices still admit color i. */
static int color(set left,set a,set b,set c,set d,set f,set g,set h,set l){
    probes++;
    if(--budget<0)return 0;
    if(!left)return emit(f,g,h,l);
    set p=a|b,q=c|d;
    if(left&~(p|q))return 0;
    set both=a&b,last=c&d;
    set T=left&~(both|last|(p&q));
    if(!T){
        T=left&~((both&q)|(last&p));
        if(!T)T=left&~(both&last);
        if(!T)T=left;
    }
    set X=T&-T;
    int e=low(X);
    set ok=~conf[e];left^=X;
    if((a&X)&&color(left,a&ok,b,c,d,f|X,g,h,l))return 1;
    if((b&X)&&color(left,a,b&ok,c,d,f,g|X,h,l))return 1;
    if((c&X)&&color(left,a,b,c&ok,d,f,g,h|X,l))return 1;
    if(h&&(d&X)&&color(left,a,b,c,d&ok,f,g,h,l|X))return 1;
    return 0;
}
static int proposal(int w,int d,int lim,unsigned char *target){
    build(w,d);budget=lim;where=target;
    set A0[4]={0},Y[4]={use,use,use,use};
    set forced=w>=0?0:st[0],Z=use;
    for(int i=0;i<(w>=0?2:4);i++){
        int e=w>=0?port[i]:low(forced);forced&=forced-1;
        Z^=E(e);Y[i]&=~conf[e];A0[i]=E(e);
    }
    return color(Z,Y[0],Y[1],Y[2],Y[3],A0[0],A0[1],A0[2],A0[3]);
}
static int tryodd(int v,int lim){
    int successes=0;
    for(int k=0;k<3;k++){
        if(proposal(v,k,lim,data+1+bytes*successes))successes++;
        if(successes==2){data[0]=(unsigned char)(v+1);return 1;}
        if(successes==0&&k==1)return 0;
    }
    return 0;
}
static int smallcut(void){
    set S=0;
    for(vset i=1;i<V(n-1);i++){
        S^=inc[low(i)];
        if(card(S)<=4){
            vset shore=i^(i>>1);
            int many=card(shore);
            if(many>=2&&many<=n-2){
                data[0]=255;
                for(int j=0;j<3;j++)data[1+j]=(unsigned char)(shore>>(8*j));
                return 1;
            }
        }
    }
    return 0;
}
static int clique(void){
    /* A K4 in this quartic graph has a four-edge boundary. */
    for(int a=0;a<n;a++){
        for(vset X=adj[a]&-V(a+1);X;X&=X-1){
            int b=low(X);
            vset Y=adj[a]&adj[b]&-V(b+1);
            while(Y&(Y-1)){
                int c=low(Y);Y&=Y-1;
                if(adj[c]&Y){
                    vset Z=V(a)|V(b)|V(c)|V(low(adj[c]&Y));
                    data[0]=255;
                    for(int s=0;s<3;s++)data[s+1]=(unsigned char)(Z>>(8*s));
                    return 1;
                }
            }
        }
    }
    return 0;
}
static int solve(void){
    data[0]=0;
    if(n>=6&&clique()){skips++;return 4;}
    if(n%2==0){
        if(proposal(-1,0,580,data+1))return bytes+1;
        late++;
    }else{
        if(tryodd(0,210))return 2*bytes+1;
        late++;
        for(int v=1;v<4;v++)if(tryodd(v,280))return 2*bytes+1;
    }
    if(smallcut()){skips++;return 4;}
    if(!(n%2)&&proposal(-1,0,8000,data+1))return bytes+1;
    for(int v=0;v<n;v++)if(tryodd(v,2400))return 2*bytes+1;
    data[0]=254;return 1;
}
int main(int argc,char **argv){
    demand(argc>=4&&argc<=7);
    n=atoi(argv[1]);m=2*n;bytes=(m+3)/4;
    demand(n>=5&&n<=MAXN);
    FILE *G=fopen(argv[2],"rb"),*P=fopen(argv[3],"wb");demand(G&&P);
    uint64_t first=argc>4?strtoull(argv[4],0,10):0;
    uint64_t length=argc>5?strtoull(argv[5],0,10):UINT64_C(3000000000);
    step=2+(n*(n-1)/2+5)/6;
    char str[128];
    if(fgets(str,sizeof(str),G)){
        int size=(int)strlen(str);demand(size==step||size==step+1);step=size;
    }
#ifdef _WIN32
    demand(!_fseeki64(G,(int64_t)step*first,SEEK_SET));
#else
    demand(!fseek(G,(long)(step*first),SEEK_SET));
#endif
    clock_t t0=clock();
    uint64_t misses=0,proper=0,split=0;
    for(number=0;number<length&&fgets(str,sizeof(str),G);number++){
        demand((int)strlen(str)==step);
        readGraph(str);
        int cnt=solve();
        if(data[0]==254){
            if(misses<8)fprintf(stderr,"unresolved graph %"PRIu64"\n",number+first);
            misses++;
        }else if(data[0]==0)proper++;
        else if(data[0]<254)split++;
        demand(fwrite(data,1,cnt,P)==(size_t)cnt);
    }
    demand(!ferror(G)&&!ferror(P)&&fclose(G)==0&&fclose(P)==0);
    printf("COLORBASE n=%d start=%"PRIu64" graphs=%"PRIu64" proper=%"PRIu64" split=%"PRIu64" skipped=%"PRIu64" unresolved=%"PRIu64" late=%"PRIu64" probes=%"PRIu64" found=%"PRIu64" rejected=%"PRIu64" seconds=%.2f\n",
    n,first,number,proper,split,skips,misses,late,probes,candidates,tree_fail,(double)(clock()-t0)/CLOCKS_PER_SEC);
    return 0;
}
