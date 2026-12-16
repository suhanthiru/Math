/* Independent simple-support census check, with a count of weighted orbits.
 * cover n k main.g6 main.txt extras.g6
 * cover n k -split all.g6 extras.g6
 * See cover.py for the independent count of labelled graphs.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
typedef uint32_t mask;
typedef uint64_t u64;
#define N 20
#define M 40
#define B(t) (UINT32_C(1)<<(t))
static int n,k,m,idx;
#define OK(q) do{if(!(q)){fprintf(stderr,"cover:%d id %d failed %s\n",__LINE__,idx,#q);exit(1);}}while(0)
static int count(mask a){return __builtin_popcount(a);}
static int low(mask a){return __builtin_ctz(a);}

static mask adj[N];
static int a[M],b[M],num[N][N];
static mask all;
static void decode(char *s){
    OK((int)strcspn(s,"\n\r")==1+(n*(n-1)/2+5)/6&&s[0]==n+63);
    int t=0,z=0;
    memset(adj,0,sizeof(adj));
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++){
        int p=s[1+t/6]-63;
        OK(p>=0&&p<64);
        if(p&(32>>(t%6))){
            OK(z<m);
            adj[i]|=B(j);adj[j]|=B(i);
            num[i][j]=num[j][i]=z;a[z]=i;b[z]=j;z++;
        }
    }
    OK(z==m);
    for(int v=0;v<n;v++)OK(count(adj[v])>=3);
}
static int block(void){
    for(int i=0;i<n;i++){
        mask left=all^B(i),seen=left&(-left),open=seen;
        do{
            mask h=adj[low(open)]&left&~seen;
            open=(open&(open-1))|h;seen|=h;
        }while(open);
        if(seen!=left)return 0;
    }
    return 1;
}

/* Full canonical adjacency strings, no hash-only comparisons. */
typedef struct {u64 t[3];} key;
static key *dict;
static size_t size,cap;
static int nullkey(key x){return !(x.t[0]|x.t[1]|x.t[2]);}
static u64 mix(u64 a){
    a=(a^(a>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    a=(a^(a>>27))*UINT64_C(0x94d049bb133111eb);
    return a^(a>>31);
}
static void insert(key x){
    if(3*(size+1)>2*cap){
        key *old=dict;
        size_t c=cap;size=0;cap=cap?2*cap:1024;
        dict=calloc(cap,sizeof(key));OK(dict);
        for(size_t i=0;i<c;i++)if(!nullkey(old[i]))insert(old[i]);
        free(old);
    }
    size_t i=mix(x.t[0]+mix(x.t[1]+mix(x.t[2])))&(cap-1);
    while(!nullkey(dict[i])){
#ifdef AUGMENT
        if(memcmp(dict[i].t,x.t,sizeof(x.t))==0)return;
#else
        OK(memcmp(dict[i].t,x.t,sizeof(x.t))!=0);
#endif
        i=(i+1)&(cap-1);
    }
    dict[i]=x;size++;
}
typedef struct {unsigned char w[M+1];} point;
static point *pts;
static unsigned char *rep;
static int nr,room;
static int cmp(const void *p,const void *q){return memcmp(p,q,(size_t)m+1);}
static key best;
static int base[N];
static u64 aut;
static int ntypes;
static u64 orders[4096],freq[4096];
static u64 den[256],weighted,full,active;
static void visit(int *order,u64 mult){
    int pos[N];
    for(int i=0;i<n;i++)pos[order[i]]=i;
    key cur={{0}};
    for(int i=0;i<m;i++){
        int x=pos[a[i]],y=pos[b[i]];
        int e=x<y ? y*(y-1)/2+x : x*(x-1)/2+y;
        cur.t[e/64]|=UINT64_C(1)<<(e%64);
    }
    int test=aut?memcmp(cur.t,best.t,sizeof(best.t)):-1;
    if(test>0)return;
    if(test<0){
        best=cur;
        aut=mult;
        if(nr){memcpy(base,order,n*sizeof(int));memset(rep,1,nr);}
        return;
    }
    aut+=mult;
    if(!nr)return;
    OK(mult==1);
    int perm[M];
    for(int i=0;i<m;i++){
        int v=base[pos[a[i]]],w=base[pos[b[i]]];
        OK(adj[v]&B(w));
        perm[i]=num[v][w];
    }
    for(int j=0;j<nr;j++){
        point im;
        for(int i=0;i<m;i++)im.w[perm[i]]=pts[j].w[i];
        im.w[m]=pts[j].w[m];
        if(cmp(&im,&pts[j])<0)rep[j]=0;
        OK(bsearch(&im,pts,nr,sizeof(point),cmp));
    }
}

/* Ordered partition refinement by neighbor counts. A branch selects one
 * vertex from the first smallest nonsingleton cell and puts it first. */
static void search(mask *cells,int r,u64 mult){
    int changed;
    do{
        changed=0;
        for(int s=0;s<r&&r<n;s++){
            mask splitter=cells[s];
            for(int h=0;h<r;h++)if(cells[h]&(cells[h]-1)){
                mask by[N]={0},digits=0;
                for(mask t=cells[h];t;t&=t-1){
                    int u=low(t),d=count(adj[u]&splitter);
                    by[d]|=B(u);digits|=B(d);
                }
                int z=count(digits)-1;
                if(z){
                    memmove(cells+h+1+z,cells+h+1,(r-1-h)*sizeof(mask));
                    r+=z;
                    int p=h;
                    for(mask t=digits;t;t&=t-1)cells[p++]=by[low(t)];
                    h+=z;changed=1;
                }
            }
        }
    }while(changed&&r<n);
    if(r==n){
        int order[N];
        for(int i=0;i<n;i++)order[i]=low(cells[i]);
        visit(order,mult);return;
    }
    int h=-1,l=n+1;
    for(int i=0;i<r;i++){
        int v=count(cells[i]);
        if(v>1&&v<l){l=v;h=i;}
    }
    OK(h>=0);
    mask child[N];
    for(mask t=cells[h];t;){
        int i=low(t);mask rest=cells[h]^B(i);
        t&=t-1;
        int same=1;
        /* On graphs without weights, merge sibling branches related by
           the single transposition of twins. Retain exact multiplicity. */
        if(!nr)for(mask w=t;w;w&=w-1){
            int j=low(w);
            if(!((adj[i]^adj[j])&~(B(i)|B(j)))){same++;t^=B(j);}
        }
        memcpy(child,cells,h*sizeof(mask));child[h]=B(i);child[h+1]=rest;
        memcpy(child+h+2,cells+h+1,(r-h-1)*sizeof(mask));
        search(child,r+1,mult*same);
    }
}
static void record(void){
    if(nr>1){
        qsort(pts,nr,sizeof(point),cmp);
        for(int i=1;i<nr;i++)OK(cmp(pts+i-1,pts+i)!=0);
    }
    mask cells[N]={all};aut=0;search(cells,1,1);
    OK(aut>0&&!nullkey(best));
    insert(best);
    int t;
    for(t=0;t<ntypes;t++)if(orders[t]==aut)break;
    if(t==ntypes){OK(ntypes<4096);orders[ntypes++]=aut;}
    freq[t]++;
    if(nr){
        full+=nr;active++;
        for(int i=0;i<nr;i++)if(rep[i]){den[pts[i].w[m]]++;weighted++;}
    }
}

/* Variant for checking the labelled count of connected simple quartics.
 * The enumeration of the separated class uses all cuts, not just a
 * connectivity or edge-connectivity library call. */
static int prime4(void){
    u64 inc[N]={0},T=0;
    for(int i=0;i<m;i++){
        inc[a[i]]|=UINT64_C(1)<<i;inc[b[i]]|=UINT64_C(1)<<i;
    }
    for(mask i=1;i<B(n-1);i++){
        T^=inc[low(i)];
        if(__builtin_popcountll(T)<6){
            int s=count(i^(i>>1));
            if(s>=2&&s<=n-2)return 0;
        }
    }
    return 1;
}
static int quartic(char **argv){
    FILE *G=fopen(argv[4],"r"),*F=fopen(argv[5],"wb");OK(G&&F);
    char s[256];clock_t t=clock();
    int kept=0;
    while(fgets(s,sizeof(s),G)){
        decode(s);
        for(int i=0;i<n;i++)OK(count(adj[i])==4);
        mask reached=1,prev=0;
        while(reached!=prev){
            mask nbors=0;
            for(mask h=reached^prev;h;h&=h-1)nbors|=adj[low(h)];
            prev=reached;reached|=nbors;
        }
        OK(reached==all);
        record();
        if(prime4()){kept++;fputs(s,F);}
        idx++;
    }
    OK(feof(G)&&!ferror(G)&&!ferror(F)&&fclose(F)==0&&size==(size_t)idx);
    printf("n %d connected %d prime %d seconds %.2f\n",n,idx,kept,
           (double)(clock()-t)/CLOCKS_PER_SEC);
    for(int i=0;i<ntypes;i++)printf("aut %"PRIu64" %"PRIu64"\n",orders[i],freq[i]);
    fclose(G);free(dict);
    return 0;
}

int main(int argc,char **argv){
    OK(argc==6);
    n=atoi(argv[1]);k=atoi(argv[2]);m=n+k;
    OK(n>=5&&n<=N&&m<=M&&k>=3);
    all=B(n)-1;
    if(!strcmp(argv[3],"-quartic")){OK(k==n);return quartic(argv);}
    clock_t start=clock();
    char buf[256];
    if(!strcmp(argv[3],"-split")){
        FILE *G=fopen(argv[4],"r"),*out=fopen(argv[5],"wb");OK(G&&out);
        int extra=0;
        while(fgets(buf,sizeof(buf),G)){
            decode(buf);
            if(!block()){fputs(buf,out);extra++;}
            idx++;
        }
        OK(feof(G)&&!ferror(G)&&!ferror(out)&&fclose(out)==0);fclose(G);
        printf("SPLIT n=%d k=%d all=%d extras=%d\n",n,k,idx,extra);
        return 0;
    }
    FILE *G=fopen(argv[3],"r"),*F=fopen(argv[4],"r"),*extra=fopen(argv[5],"r");
    OK(G&&F&&extra);
    int id,more=fscanf(F,"%d",&id);
    while(fgets(buf,sizeof(buf),G)){
        decode(buf);OK(block());
        nr=0;
        while(more==1&&id==idx){
            if(nr==room){
                room=room?2*room:64;
                pts=realloc(pts,room*sizeof(point));rep=realloc(rep,room);
                OK(pts&&rep);
            }
            int d;
            OK(fscanf(F,"%d",&d)==1&&d>=2&&d<=255);
            pts[nr].w[m]=(unsigned char)d;
            for(int i=0;i<m;i++){
                int v;OK(fscanf(F,"%d",&v)==1&&v>0&&v<=d);
                pts[nr].w[i]=(unsigned char)v;
            }
            nr++;more=fscanf(F,"%d",&id);
        }
        OK(more==EOF||(more==1&&id>idx));
        record();idx++;
    }
    OK(idx>0&&feof(G)&&!ferror(G)&&more==EOF&&feof(F)&&!ferror(F));
    int good=idx;nr=0;
    while(fgets(buf,sizeof(buf),extra)){
        decode(buf);OK(!block());
        record();idx++;
    }
    OK(feof(extra)&&!ferror(extra)&&size==(size_t)idx);
    printf("n %d k %d blocks %d extra %d active %"PRIu64" full %"PRIu64" orbits %"PRIu64" seconds %.2f\n",
           n,k,good,idx-good,active,full,weighted,(double)(clock()-start)/CLOCKS_PER_SEC);
    for(int i=0;i<ntypes;i++)printf("aut %"PRIu64" %"PRIu64"\n",orders[i],freq[i]);
    for(int i=2;i<256;i++)if(den[i])printf("den %d %"PRIu64"\n",i,den[i]);
    fclose(G);fclose(F);fclose(extra);free(dict);free(pts);free(rep);
    return 0;
}
