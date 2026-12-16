/* Verify one large quartic certificate stream, from the physical graph up.
 * No search heuristics. A 254 marker is *not* a success: the corresponding
 * graph is written out for the separate verifier.
 * check_color n graph6 colors out-exceptions [limit]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#include <time.h>
enum { MAX=20, CAP=40 };
typedef uint64_t W;
static int n,m,P[CAP],Q[CAP],port[MAX][4];
static uint64_t id;
#define must(p) do{if(!(p)){fprintf(stderr,"check_color:%d index=%"PRIu64" %s\n",__LINE__,id,#p);exit(2);}}while(0)

static void parse(char *s){
    must(s[0]==n+63);
    int length=(n*(n-1)/2+5)/6,t=0;
    must((int)strcspn(s,"\r\n")==length+1);
    int d[MAX]={0},a=0,b=1;
    for(int i=1;i<=length;i++){
        int x=s[i]-63;
        must(0<=x&&x<64);
        for(int j=5;j>=0;j--){
            if((x>>j)&1){
                must(b<n&&t<m&&d[a]<4&&d[b]<4);
                P[t]=a;Q[t]=b;port[a][d[a]++]=t;port[b][d[b]++]=t;t++;
            }
            a++;
            if(a==b){a=0;b++;}
        }
    }
    must(t==m);
    for(int v=0;v<n;v++)must(d[v]==4);
}
static int current[CAP],other[CAP],color[CAP],len;
static unsigned char buffer[65536];
static size_t nextbyte,available;
static unsigned getbyte(FILE *buf){
    if(nextbyte==available){
        available=fread(buffer,1,sizeof(buffer),buf);
        must(available>0);nextbyte=0;
    }
    return buffer[nextbyte++];
}

static int link(int j,int x){
    return P[j]==x ? Q[j]:P[j];
}
static int parent[MAX];
static int root(int a){while(a!=parent[a])a=parent[a];return a;}
static int nodes,weight[12][12],group[12];
static void partitions(int pos,int highest,int crossing){
    if(pos==nodes){
        must(crossing>=6*highest);return;
    }
    for(int label=0;label<=highest+1;label++){
        group[pos]=label;
        int num=crossing;
        for(int j=0;j<pos;j++)if(group[j]!=label)num+=weight[pos][j];
        partitions(pos+1,label>highest?label:highest,num);
    }
}
static void pack(int c,int d,int w){
    for(int v=0;v<n;v++)parent[v]=v;
    for(int j=0;j<len;j++)if(color[j]==c||color[j]==d){
        int a=root(current[j]),b=root(other[j]);parent[a]=b;
    }
    int index[MAX];
    nodes=0;
    for(int v=0;v<n;v++)if(v!=w&&parent[v]==v)index[v]=nodes++;
    must(nodes>=1&&nodes<=10);
    if(nodes==1)return;
    int total=0;
    if(nodes>2)memset(weight,0,sizeof(weight));
    for(int j=0;j<len;j++)if(color[j]!=c&&color[j]!=d){
        int x=index[root(current[j])],y=index[root(other[j])];
        if(x!=y){
            total++;
            if(nodes>2){weight[x][y]++;weight[y][x]++;}
        }
    }
    must(total>=6*(nodes-1));
    if(nodes>2){group[0]=0;partitions(1,0,0);}
}
static int record(FILE *file,int w){
    int C[CAP];
    for(int j=0;j<m;j+=4){
        unsigned z=getbyte(file);
        for(int b=0;b<4&&j+b<m;b++){
            C[j+b]=z%4;z/=4;
        }
        must(!z);
    }
    int mate=-1;len=0;
    for(int e=0;e<m;e++)if(P[e]!=w&&Q[e]!=w){
        current[len]=P[e];other[len]=Q[e];color[len]=C[e];len++;
    }
    for(int u=0;u<n;u++){
        int freq[4]={0};
        for(int j=0;j<4;j++)freq[C[port[u][j]]]++;
        if(u==w){
            int inserted=0;
            for(int j=0;j<4;j++){
                if(!freq[j])continue;
                must(freq[j]==2);
                int a=-1,b=-1;
                for(int q=0;q<4;q++)if(C[port[u][q]]==j){
                    if(a<0)a=port[u][q];else b=port[u][q];
                }
                if(a==port[u][0])mate=b;
                current[len]=link(a,u);other[len]=link(b,u);color[len]=j;
                must(current[len]!=other[len]);len++;inserted++;
            }
            must(inserted==2&&mate>=0);
        }else{
            for(int j=0;j<4;j++)must(freq[j]==1);
        }
    }
    must(len==m-2*(w>=0));
    for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)pack(a,b,w);
    return mate;
}
int main(int argc,char **argv){
    must(argc==5||argc==6);
    n=atoi(argv[1]);m=2*n;must(5<=n&&n<=MAX);
    FILE *input=fopen(argv[2],"rb"),*out=fopen(argv[4],"wb");
    FILE *file=!strcmp(argv[3],"-")?stdin:fopen(argv[3],"rb");
    must(input&&out&&file);
    W stop=argc==6?strtoull(argv[5],NULL,10):UINT64_MAX;
    W proper=0,skip=0,fail=0,split=0;
    char str[128];
    clock_t start=clock();
    while(id<stop&&fgets(str,sizeof(str),input)){
        parse(str);
        unsigned flag=getbyte(file);
        if(flag==255){
            unsigned z=getbyte(file);z+=getbyte(file)<<8;z+=getbyte(file)<<16;
            must(z<(1u<<n)&&__builtin_popcount(z)>=2&&__builtin_popcount(z)<=n-2);
            int boundary=0;
            for(int e=0;e<m;e++)boundary+=((z>>P[e])^(z>>Q[e]))&1;
            must(boundary<=4);skip++;
        }else if(!flag){
            record(file,-1);proper++;
        }else if(flag==254){
            must(fprintf(out,"%"PRIu64" %s",id,str)>0);fail++;
        }else{
            must((int)flag<=n);
            int u=(int)flag-1;
            int a=record(file,u);
            int b=record(file,u);
            must(a!=b);split++;
        }
        id++;
    }
    must(id>0&&!ferror(input)&&(feof(input)||id==stop));
    must(nextbyte==available&&fgetc(file)==EOF&&feof(file)&&!ferror(file));
    must(!ferror(out)&&fclose(out)==0&&fclose(input)==0);
    printf("COLOR_CHECK n=%d graphs=%"PRIu64" proper=%"PRIu64" split=%"PRIu64" skipped=%"PRIu64" extra=%"PRIu64" seconds=%.2f\n",n,id,proper,split,skip,fail,(double)(clock()-start)/CLOCKS_PER_SEC);
    return 0;
}
