#include <stdint.h>
#include <string.h>
#include <limits.h>
typedef uint64_t U;
#define B(i) (UINT64_C(1) << (i))
#define EACH(j,w) for(U rem ## j = (w), j; rem ## j && ((j=__builtin_ctzll(rem ## j)),1); rem ## j &= rem ## j - 1)
// Collapsed source and sink indices 0 and 1. Others start at 2.
__declspec(dllexport) int marked(int n,int m,int k,int* edges,int r,int* masks,int* cut,signed char *Z,signed char *delta){
    if(m+1-n>=64 || n>15 || m>=64)return -1;
    int h=m+1-n;
    U all=B(h)-1;
    int adj[64][64],tab[64],prev[64],ord[64];
    U part[64];
    for(int i=n+1;i<m;i++)tab[i]=i+1-n;
    for(int e=0;e<r;e++){
        int mask=masks[e];
        U row[64]={0};
        for(int i=0;i<h;i++)memset(adj[i],0,h*sizeof(int));
        for(int i=0;i<=n;i++)tab[i]=1-((mask>>i)&1);
        for(int f=0;f<k;f++){
            int a=tab[edges[3*f]],b=tab[edges[3*f+1]],w=edges[3*f+2];
            if(a!=b && w){row[a]|=B(b);row[b]|=B(a);adj[a][b]+=w;adj[b][a]+=w;}
        }
        int sum=adj[0][1];row[0]&=~B(1);adj[0][1]=0;
        U seen;
        while(1){
            int count=1;
            ord[0]=0;prev[0]=-1;seen=1;
            for(int a=0;a<count;a++){
                int i=ord[a];U next=row[i]&~seen;
                seen|=next;
                if(next&2){prev[1]=i;break;}
                EACH(j,next){ord[count++]=j;prev[j]=i;}
            }
            if(!(seen&2))break;
            int z=INT_MAX;
            for(int j=1;j;j=prev[j]){
                int w=adj[prev[j]][j];if(z>w)z=w;
            }
            sum+=z;
            for(int j=1;j;j=prev[j]){
                int i=prev[j];
                adj[i][j]-=z;adj[j][i]+=z;if(!adj[i][j])row[i]&=~B(j);row[j]|=B(i);
            }
        }
        cut[e]=sum;
        U sink=2;
        for(int t=0;t<h;t++){
            U last=sink;
            EACH(i,all&~seen&~sink)if(row[i]&sink)sink|=B(i);
            if(sink==last)break;
        }
        U free=all&~(seen|sink);
        EACH(i,free)row[i]=(row[i]&free)|B(i);
        EACH(a,free)EACH(i,free)if(row[i]&B(a))row[i]|=row[a];
        EACH(i,seen)part[i]=seen;
        EACH(i,sink)part[i]=sink;
        EACH(i,free){
            U x=0;EACH(j,row[i])if(row[j]&B(i))x|=B(j);part[i]=x;
        }
        for(int i=0;i<m;i++)Z[i*r+e]=(int)((seen>>tab[i])&1)-(int)((sink>>tab[i])&1);
        for(int i=0;i<k;i++){
            int a=tab[edges[3*i]],b=tab[edges[3*i+1]];
            delta[i*r+e]=!(part[a]&B(b));
        }
    }
    return 0;
}
