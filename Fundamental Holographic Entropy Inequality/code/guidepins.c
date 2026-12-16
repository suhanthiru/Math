/* Compute extra pin inequalities from forced medians. Search only. */
#include "sparsebox.c"
static inline int dd(Code a,Code b){
   return __builtin_popcountll(a.lo^b.lo)+__builtin_popcountll(a.hi^b.hi);
}
API int rejects(int n,int N,W*X,int*Z,Code*P,W*A,Code*B,int*first,int*tight){
   int count=0;
   for(int x=0;x<n;x++){
       W orig=X[x];Code goal=P[Z[x]];
       int k=-1,r=0;
       for(int j=0;j<N;j++){
           int d=2*__builtin_popcountll(orig^A[j])-dd(goal,B[j]);
           if(d<0){k=j;break;}
           r+=d==0;
       }
       if(k>=0)count++;
       first[x]=k;tight[x]=r;
       if(x%1000000==999999){fprintf(stderr,"audit extra %d broken %d time %.1f\n",x+1,count,clock()/(double)CLOCKS_PER_SEC);fflush(stderr);}
   }
   return count;
}
static void radix(int m,int*I,int*dist){
    int order[40]={0};
    for(int j=0;j<m;j++)order[1+dist[j]/2]++;
    for(int j=1;j<40;j++)order[j]+=order[j-1];
    for(int j=0;j<m;j++)I[order[dist[j]/2]++]=j;
}
API int reduce_extra(int n,int m,int K,int stride,W*ball,unsigned char*dx,
                    int N,W*X,Code*P,W*A,Code*B,int*C,int*D,
                    int limit,int*mx,int*q,int qn){
   int *list=malloc(m*sizeof(int)),*r=malloc(N*sizeof(int)),*I=malloc(N*sizeof(int));
   Box b={0};Box*g=&b;g->K=K;g->D=D;g->m=m;g->stride=stride;g->A=ball;
   g->u=(m+63)/64;g->tmp=malloc(g->u*sizeof(W));
   if(!list||!r||!I||!g->tmp){free(list);free(r);free(I);free(g->tmp);return -1;}
   int a=0,u=0,lost=0;
   for(int ii=0;ii<qn;ii++){
       int x=q?q[ii]:ii;
       if(C[x]==1||C[x]>limit)continue;
       int cnt=C[x],*d=domain(g,x);
       if(cnt>K){
           d=list;Code f=compact(dx+9*x);
           g->X=&f;cnt=pins(g,0,d,m);
       }
       if(cnt!=C[x])abort();
       for(int j=0;j<N;j++)r[j]=2*__builtin_popcountll(X[x]^A[j]);
       radix(N,I,r);
       for(int t=0;t<N;t++){
           int j=I[t];int h=r[j];
           if(mx&&h>mx[x])break;
           if(h>=100)break;
           Code f=B[j];int z=0;
           for(int w=0;w<cnt;w++){
               int k=d[w];
               if(dd(P[k],f)<=h)d[z++]=k;
           }
           cnt=z;
           if(cnt<=1)break;
       }
       if(!cnt){fprintf(stderr,"zero at %d\n",x);u=-x-1;goto out;}
       if(cnt<=K){
           lost+=cnt<C[x];C[x]=cnt;u++;
           if(d==list)memcpy(domain(g,x),d,cnt*sizeof(int));
       }
       a++;if(a%50000==0){fprintf(stderr,"extra %d of %d compact %d reduced %d sec %.1f\n",a,qn,u,lost,clock()/(double)CLOCKS_PER_SEC);fflush(stderr);}
   }
out:
   free(list);free(r);free(I);free(g->tmp);return u;
}
