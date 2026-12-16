/* Bounded memory isomorphism coverage verifier for regular graphs.
 * Initialize canonical refinement using rooted walk/neighbor invariants.
 * A hash collision in a color may require extra branching. Only success
 * with pairwise distinct hashes of the final canonical keys is accepted.
 * fastcanon order in.g6 hash-bucket-prefix [limit [seed]]
 * fastcanon -check filename [other-files...]
 */
#define main cover_entry
#include "cover.c"
#undef main
#define NB 32
static u64 salt;
static FILE *buckets[NB];
static u64 color[N],nextcol[N];
static int near[N][4];
static void signature(void){
    for(int u=0;u<n;u++){
        int z=0;
        for(mask t=adj[u];t;t&=t-1)near[u][z++]=low(t);
        OK(z==4);
        mask a0=adj[near[u][0]],a1=adj[near[u][1]];
        mask a2=adj[near[u][2]],a3=adj[near[u][3]];
        mask p=a0|a1,q=a2|a3,x=a0&a1,y=a2&a3;
        /* Counts of vertices having at least 1,2,3,4 common neighbors
           with u, plus number of adjacent pairs in its neighborhood. */
        mask two=x|y|(p&q),three=(p&y)|(q&x),four=x&y;
        unsigned h=count(p|q)+32*count(two)+1024*count(three)+32768*count(four);
        h+=1048576*(count(a0&adj[u])+count(a1&adj[u])+count(a2&adj[u])+count(a3&adj[u]));
        color[u]=mix(h+1);
    }
    for(int i=0;i<5;i++){
        for(int v=0;v<n;v++){
            const int *a0=near[v];
            u64 t=color[a0[0]]+color[a0[1]]+color[a0[2]]+color[a0[3]];
            nextcol[v]=mix(t+color[v]*UINT64_C(77772943339998381));
        }
        memcpy(color,nextcol,sizeof(color));
    }
}
static u64 canonical(void){
    signature();
    int order[N];
    for(int i=0;i<n;i++){
        int j=i;
        while(j&&color[order[j-1]]>color[i]){
            order[j]=order[j-1];j--;
        }
        order[j]=i;
    }
    mask cells[N]={0};int r=0;
    for(int i=0;i<n;i++){
        if(!i||color[order[i]]!=color[order[i-1]])r++;
        cells[r-1]|=B(order[i]);
    }
    aut=0;
    if(r==n)visit(order,1);
    else search(cells,r,1);
    OK(aut&& !nullkey(best));
    int t;
    for(t=0;t<ntypes;t++)if(orders[t]==aut)break;
    if(t==ntypes){OK(ntypes<4096);orders[ntypes++]=aut;}
    freq[t]++;
    return mix((best.t[0]+salt)^mix(best.t[1]+mix(best.t[2]+salt)));
}
static int check_group(int argc,char **argv){
    size_t cap=1024,used=0;
    u64 *x=malloc(cap*sizeof(u64));OK(x);
    for(int i=2;i<argc;i++){
        FILE *F=fopen(argv[i],"rb");OK(F);
        const size_t batch=16384;
        unsigned char buf[8*16384];
        for(;;){
            size_t t=fread(buf,1,batch*8,F);
            OK(!(t%8));t/=8;
            if(cap<used+t){
                cap=2*cap+t;
                x=realloc(x,cap*sizeof(u64));OK(x);
            }
            memcpy(x+used,buf,t*sizeof(u64));used+=t;
            if(t<batch)break;
        }
        OK(feof(F)&&!ferror(F)&&fclose(F)==0);
    }
    if(used){
        u64 *y=malloc(used*sizeof(u64));OK(y);
        for(int k=0;k<8;k++){
            size_t slot[256]={0},p=0;
            for(size_t i=0;i<used;i++)slot[(x[i]>>(8*k))&255]++;
            for(int i=0;i<256;i++){
                size_t v=slot[i];slot[i]=p;p+=v;
            }
            OK(p==used);
            for(size_t i=0;i<used;i++)y[slot[(x[i]>>(8*k))&255]++]=x[i];
            u64 *z=x;x=y;y=z;
        }
        for(size_t i=1;i<used;i++)OK(x[i-1]<x[i]);
        free(y);
    }
    free(x);printf("DISTINCT %zu\n",used);return 0;
}
int main(int argc,char **argv){
    if(argc>2&&!strcmp(argv[1],"-check"))return check_group(argc,argv);
    OK(4<=argc&&argc<=6);
    n=k=atoi(argv[1]);m=2*n;
    OK(5<=n&&n<=20);
    all=B(n)-1;
    int limit=argc>=5?atoi(argv[4]):2000000000;
    salt=argc==6?strtoull(argv[5],0,10):0;
    for(int j=0;j<NB;j++){
        char path[1024];
        OK(snprintf(path,sizeof(path),"%s.%02d",argv[3],j)<(int)sizeof(path));
        buckets[j]=fopen(path,"wb");OK(buckets[j]);
    }
    FILE *F=fopen(argv[2],"rb");OK(F);
    clock_t t0=clock();char line[128];
    while(idx<limit&&fgets(line,sizeof(line),F)){
        decode(line);
        /* Connectedness is required by the labelled comparison. */
        mask h=1,visited=1;
        while(h){
            mask newbits=adj[low(h)]&~visited;
            h=(h&(h-1))|newbits;visited|=newbits;
        }
        OK(visited==all);
        u64 hash=canonical();
        OK(fwrite(&hash,sizeof(hash),1,buckets[hash%NB])==1);idx++;
    }
    OK(idx>0&&(feof(F)||idx==limit)&&!ferror(F)&&fclose(F)==0);
    for(int j=0;j<NB;j++)OK(!ferror(buckets[j])&&fclose(buckets[j])==0);
    printf("CANON n=%d count=%d seed=%"PRIu64" seconds=%.2f\n",n,idx,salt,(double)(clock()-t0)/CLOCKS_PER_SEC);
    for(int i=0;i<ntypes;i++)printf("aut %"PRIu64" %"PRIu64"\n",orders[i],freq[i]);
    return 0;
}
