/* Shrink the pin radii using the graph metric that remains after freezing
   output bits. A primitive for the exploratory search only. */
#include "sparsebox.c"
API int project(int n,int m,Edge*e,int count,int k,int *src,int *group,unsigned char*dists,int limit){
    int *idx=calloc(n+1,sizeof(int)),*at=calloc(n,sizeof(int)),*q=malloc(n*sizeof(int));
    int *inq=calloc(n,sizeof(int)); unsigned char*d=malloc(n);
    unsigned *nb=malloc(2*(size_t)m*sizeof(unsigned));
    if(!idx||!at||!q||!inq||!d||!nb)return -1;
    for(int j=0;j<m;j++){idx[e[j].a+1]++;idx[e[j].b+1]++;}
    for(int i=1;i<=n;i++)idx[i]+=idx[i-1];
    for(int j=0;j<m;j++){
        int a=e[j].a,b=e[j].b,h=e[j].d;
        nb[idx[a]+at[a]++]=(b<<3)+h;
        nb[idx[b]+at[b]++]=(a<<3)+h;
    }
    int rc=0;double end=clock()/(double)CLOCKS_PER_SEC+limit;
    for(int i=0;i<k;i++){
        int p=0,t=0;memset(d,126,n);
        for(int x=0;x<count;x++)if(group[x]==i){
            int u=src[x];if(!d[u])continue;
            q[t++]=u;inq[u]=1;d[u]=0;
        }
        while(p<t){
            int x=q[p++%n],m0=d[x];inq[x]=0;
            for(int j=idx[x];j<idx[x+1];j++){
                unsigned a=nb[j];int y=a>>3,w=m0+(a&7);
                if(d[y]>w){
                    d[y]=w;
                    if(!inq[y]){inq[y]=1;q[t++%n]=y;}
                }
            }
        }
        memcpy(dists+(size_t)n*i,d,n);
        if(i%10==9||i==0){fprintf(stderr,"pass %d of %d count %d sec %.1f\n",i+1,k,t,clock()/(double)CLOCKS_PER_SEC);fflush(stderr);}
        if(clock()/(double)CLOCKS_PER_SEC>end){rc=-2;break;}
    }
    free(idx);free(at);free(q);free(inq);free(d);free(nb);
    return rc;
}
