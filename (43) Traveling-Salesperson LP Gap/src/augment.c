/* Optional faster generator of cubic and near-cubic supports. Only used
 * to discover inputs. The independent labelled count in cover.py proves
 * completeness (including disconnected graphs). Build as a separate binary.
 *
 * augment n cube all(n-2).g6 all(n-4).g6 output.g6
 * augment n contract all(n+1).g6 k output.g6
 */
#define AUGMENT
#define main cover_main
#include "cover.c"
#undef main
static u64 tried;
static FILE *O;
static int final_n,final_m;
static void emit(int *u,int *v){
    n=final_n;m=final_m;all=B(n)-1;
    memset(adj,0,sizeof(adj));
    for(int i=0;i<m;i++){
        a[i]=u[i];b[i]=v[i];
        if(u[i]==v[i]||(adj[u[i]]&B(v[i])))return;
        adj[u[i]]|=B(v[i]);adj[v[i]]|=B(u[i]);
    }
    tried++;
    mask cells[N]={all};aut=0;search(cells,1,1);
    size_t old=size;insert(best);
    if(old==size)return;
    /* Use the first encountered labelling. */
    char s[64]={0};s[0]=n+63;
    int d=(n*(n-1)/2+5)/6;
    for(int i=0;i<m;i++){
        int x=u[i],y=v[i],w=x<y?y*(y-1)/2+x:x*(x-1)/2+y;
        s[1+w/6]|=32>>(w%6);
    }
    for(int i=1;i<=d;i++)s[i]+=63;
    s[d+1]='\n';fputs(s,O);
}
static void extend(const char *path,int delta){
    FILE *F=fopen(path,"r");OK(F);
    char line[256];
    int u[M],v[M],x[M],y[M];
    while(fgets(line,sizeof(line),F)){
        n=final_n-delta;m=3*n/2;
        decode(line);
        int m0=m,n0=n;
        for(int j=0;j<m;j++){x[j]=a[j];y[j]=b[j];}
        if(delta==4){
            int w=m0;
            for(int j=0;j<m0;j++){u[j]=x[j];v[j]=y[j];}
            for(int j=n0;j<final_n;j++)for(int h=n0;h<j;h++){
                u[w]=j;v[w]=h;w++;
            }
            OK(w==final_m);emit(u,v);
            continue;
        }
        for(int s=0;s<m0;s++)for(int t=0;t<s;t++){
            int w=0;
            for(int j=0;j<m0;j++)if(j!=s&&j!=t){
                u[w]=x[j];v[w]=y[j];w++;
            }
            u[w]=n0;v[w]=n0+1;w++;
            int z[4]={x[s],y[s],x[t],y[t]};
            for(int j=0;j<4;j++)v[w+j]=z[j];
            for(int k=1;k<4;k++){
                for(int j=0;j<4;j++)u[w+j]=n0+(j>0&&j!=k);
                OK(w+4==final_m);emit(u,v);
            }
        }
        idx++;
    }
    OK(feof(F)&&!ferror(F));fclose(F);
}
static void contract(const char *path){
    FILE *F=fopen(path,"r");OK(F);
    char line[256];
    int u[M],v[M],x[M],y[M];
    while(fgets(line,sizeof(line),F)){
        n=final_n+1;m=final_m+1;
        decode(line);
        for(int j=0;j<m;j++){x[j]=a[j];y[j]=b[j];}
        for(int t=0;t<=final_m;t++){
            int w=0;
            for(int j=0;j<=final_m;j++)if(j!=t){
                int p=x[j]==y[t]?x[t]:x[j],q=y[j]==y[t]?x[t]:y[j];
                u[w]=p-(p>y[t]);v[w]=q-(q>y[t]);w++;
            }
            emit(u,v);
        }
        idx++;
    }
    OK(feof(F)&&!ferror(F));fclose(F);
}
int main(int argc,char **argv){
    OK(argc==6);
    final_n=atoi(argv[1]);OK(final_n>=6&&final_n<=N);
    O=fopen(argv[5],"wb");OK(O);
    clock_t t0=clock();
    if(!strcmp(argv[2],"cube")){
        OK(!(final_n%2)&&final_n>=10);
        final_m=3*final_n/2;
        extend(argv[3],2);extend(argv[4],4);
    }else{
        OK(!strcmp(argv[2],"contract")&&final_n<N);
        final_m=final_n+atoi(argv[4]);OK(final_m+1<=M);
        contract(argv[3]);
    }
    OK(!ferror(O)&&fclose(O)==0);
    printf("AUGMENT n=%d k=%d tries=%"PRIu64" all=%zu seconds=%.2f\n",
           final_n,final_m-final_n,tried,size,(double)(clock()-t0)/CLOCKS_PER_SEC);
    free(dict);
    return 0;
}
