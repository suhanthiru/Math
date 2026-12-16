/* Verify the center stream without a pricing, factor, or tree algorithm.
 * Complementary 2-factors are checked against all partitions of cycles.
 * A line containing just 0 refers to one certificate in the auxiliary file.
 * All integers are checked, including in builds with NDEBUG.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>

typedef uint64_t word;
#define N 20
#define BIT(x) (UINT64_C(1)<<(x))
static int g,n,m;
#define MUST(x) do{if(!(x)){fprintf(stderr,"check_center:%d graph %d %s\n",__LINE__,g,#x);exit(2);}}while(0)
static word star[N],full;
static int a[2*N],b[2*N];
static int first(word s){return __builtin_ctzll(s);}
static int pop(word s){return __builtin_popcountll(s);}

static void readg(const char *s){
    MUST(s[0]-63==n);
    int i=0,j=1,t=0;
    memset(star,0,sizeof(star));
    int len=(int)strcspn(s,"\r\n");
    MUST(len==1+(n*(n-1)/2+5)/6);
    for(int w=1;w<len;w++){
        int z=s[w]-63;
        MUST(z>=0&&z<64);
        for(int l=32;l;l/=2){
            if(z&l){
                MUST(t<m&&j<n);
                star[i]|=BIT(t);star[j]|=BIT(t);
                a[t]=i;b[t]=j;t++;
            }
            if(++i==j)i=0,j++;
        }
    }
    MUST(t==m);
    for(i=0;i<n;i++)MUST(pop(star[i])==4);
}

static word classes[7],P[1<<7];
static int dp[1<<7];
static void trees(word F){
    /* Input is known to be 2-regular. Get the boundary of each component. */
    word unseen=BIT(n)-1;
    int r=0;
    while(unseen){
        word todo=unseen&-unseen,cut=0;
        unseen^=todo;
        while(todo){
            int v=first(todo);todo&=todo-1;
            cut^=star[v];
            for(word edges=star[v]&F;edges;edges&=edges-1){
                int e=first(edges);
                word other=BIT(a[e]^b[e]^v);
                todo|=unseen&other;unseen&=~other;
            }
        }
        MUST(r<7&&!(cut&F));classes[r++]=cut;
    }
    if(r==1)return;
    if(r==2){MUST(pop(classes[0])>=6);return;}
    /* dp[S] is the highest sum of (12 - cut size) over all partitions of S. */
    for(word s=1;s<BIT(r);s++){
        P[s]=P[s&(s-1)]^classes[first(s)];
        dp[s]=12-pop(P[s]);
        for(word t=(s-1)&s;t;t=(t-1)&s)
            if(dp[t]+dp[s^t]>dp[s])dp[s]=dp[t]+dp[s^t];
    }
    MUST(dp[BIT(r)-1]==12);
}

static FILE *cert;
static word num(void){
    int c;
    do{c=getc(cert);}while(c==10||c==13||c==32||c==9);
    MUST(c>='0'&&c<='9');
    word x=0;
    do{MUST(x<=BIT(40));x=10*x+(c-'0');c=getc(cert);}while(c>='0'&&c<='9');
    MUST(c==EOF||c==10||c==13||c==32||c==9);
    return x;
}

int main(int argc,char **argv){
    MUST(argc==5);
    n=atoi(argv[1]);m=2*n;MUST(n>=5&&n<=N);full=BIT(m)-1;
    FILE *graphs=fopen(argv[2],"rb"),*exceptions=fopen(argv[4],"wb");
    cert=!strcmp(argv[3],"-")?stdin:fopen(argv[3],"rb");
    MUST(graphs&&cert&&exceptions);
    char s[256];
    word total=0;int misses=0,three=0,peak=0;
    clock_t started=clock();
    while(fgets(s,sizeof(s),graphs)){
        readg(s);
        word size=num();
        MUST(size<=3*(word)n);
        if(!size){
            fprintf(exceptions,"%d %s",g,s);misses++;
        }else{
            word W=0,C[N][3]={{0}};
            total+=size;three+=size==3;
            if((int)size>peak)peak=(int)size;
            for(word j=0;j<size;j++){
                word w=num(),f=num();
                MUST(w>0&&w<=100000000&&f<=full);
                W+=w;
                for(int v=0;v<n;v++){
                    word t=f&star[v];
                    MUST(pop(t)==2);
                    word u=star[v]&(star[v]-1);
                    if((star[v]^u)&f)t^=star[v]^u;
                    else t=u^t;
                    MUST(pop(t)==1);
                    C[v][pop((t-1)&u)]+=w;
                }
                trees(f);trees(full^f);
            }
            for(int v=0;v<n;v++)for(int k=0;k<3;k++)MUST(3*C[v][k]==W);
        }
        g++;
    }
    MUST(g>0&&feof(graphs)&&!ferror(graphs)&&!ferror(exceptions)&&fclose(exceptions)==0);
    int z;
    while((z=fgetc(cert))!=EOF)MUST(z==10||z==13||z==32||z==9);
    MUST(feof(cert)&&!ferror(cert));fclose(graphs);fclose(cert);
    printf("CENTER_CHECK n=%d total=%d uniform=%d triples=%d exceptions=%d terms=%"PRIu64" peak=%d seconds=%.2f\n",
          n,g,g-misses,three,misses,total,peak,(double)(clock()-started)/CLOCKS_PER_SEC);
    return 0;
}
