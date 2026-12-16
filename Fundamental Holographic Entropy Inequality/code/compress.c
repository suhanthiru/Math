/* Collapse equality edges after freezing some coordinates of a near map. */
#include "sparsebox.c"
static int rootof(int*p,int q){int x=q;while(p[x]>=0)x=p[x];while(q!=x){int y=p[q];p[q]=x;q=y;}return x;}
static void linkto(int*p,int a,int b){
    int i=rootof(p,a),j=rootof(p,b);if(i==j)return;
    if(p[i]>p[j]){int x=i;i=j;j=x;}
    p[i]+=p[j];p[j]=i;
}
static inline int cost(Code v,Code w){return __builtin_popcountll(v.lo^w.lo)+__builtin_popcountll(v.hi^w.hi);}
API int compress(int n,int m,Code*Z,Edge*e,Code*mask,unsigned char*dx,int*pin,
                int*cls,unsigned char*dc,int*repr,unsigned char*slack,W*edges,int*stats){
    int*p=malloc(n*sizeof(int));
    int*id=malloc(n*sizeof(int));
    Code*u=malloc(n*sizeof(Code));
    if(!p||!id||!u){free(p);free(id);free(u);return -1;}
    for(int i=0;i<n;i++){
        p[i]=-1;id[i]=-1;u[i]=(Code){Z[i].lo&~mask->lo,Z[i].hi&~mask->hi};
    }
    int missed=0,hit=0;
    for(int j=0;j<m;j++){
        int a=e[j].a,b=e[j].b;
        int d=e[j].d-cost(u[a],u[b]);
        if(d<0){missed++;d=0;}
        if(!d){linkto(p,a,b);hit++;}
        slack[j]=d;
    }
    int cnt=0;
    for(int i=0;i<n;i++){
        int k=rootof(p,i);if(id[k]<0){id[k]=cnt;repr[cnt++]=i;}
        cls[i]=id[k];
    }
    int neq=0;
    memset(dc,127,cnt*9);
    for(int i=0;i<n;i++){
        int k=cls[i],a=repr[k];
        if(((Z[a].lo^Z[i].lo)&mask->lo)||((Z[a].hi^Z[i].hi)&mask->hi))neq++;
        for(int j=0;j<9;j++){
            int b=dx[9*i+j]-cost(u[i],u[pin[j]]);
            if(b<0)abort();
            if(b<dc[9*k+j])dc[9*k+j]=b;
        }
    }
    int c=0;
    for(int j=0;j<m;j++){
        int x=cls[e[j].a],y=cls[e[j].b];int d=slack[j];
        if(x==y)continue;
        if(x>y){int z=x;x=y;y=z;}
        edges[c++]=(((W)x<<24)|y)*8+d;
    }
    stats[0]=hit;stats[1]=missed;stats[2]=neq;stats[3]=c;stats[4]=cnt;
    free(p);free(id);free(u);return cnt;
}
