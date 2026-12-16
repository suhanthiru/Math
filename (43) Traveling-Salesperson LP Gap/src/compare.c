/* Exact comparison of the augmented and geng lists, including every weight.
 * For each graph, transport the COMPLETE list (automorphism invariant)
 * through a canonical order of its unweighted support. Compare sorted lists.
 * compare n k one.g6 one.txt two.g6 two.txt
 */
#define main cover_entry
#include "cover.c"
#undef main
typedef struct {key code; size_t start; int length,matched;} item;
static item *pool;
static size_t allocated,used,bytesused,byteroom;
static unsigned char *storage;
static int keycmp(const void *a0,const void *b0){
    return memcmp(((const item*)a0)->code.t,((const item*)b0)->code.t,sizeof(key));
}
static int rowcmp(const void *x,const void *y){return memcmp(x,y,(size_t)m+1);}
static void compare_group(int second){
    if(nr>1){
        qsort(pts,nr,sizeof(point),cmp);
        for(int h=1;h<nr;h++)OK(cmp(pts+h-1,pts+h)<0);
    }
    aut=0;mask cells[N]={all};search(cells,1,1);
    OK(aut>0&&!nullkey(best));
    item y={best,bytesused,nr,0};
    unsigned char *buf=NULL;
    size_t width=(size_t)m+1,need=width*nr;
    if(nr){
        int proj[M],q=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(adj[base[i]]&B(base[j])){
            proj[q++]=num[base[i]][base[j]];
        }
        OK(q==m);
        buf=malloc(need);OK(buf);
        for(int h=0;h<nr;h++){
            for(int j=0;j<m;j++)buf[h*width+j]=pts[h].w[proj[j]];
            buf[h*width+m]=pts[h].w[m];
            if(rep[h])weighted++;
        }
        qsort(buf,nr,width,rowcmp);
    }
    full+=nr;
    if(second){
        item *z=bsearch(&y,pool,used,sizeof(item),keycmp);
        OK(z&&!z->matched&&z->length==nr);
        if(need)OK(memcmp(storage+z->start,buf,need)==0);
        z->matched=1;
    }else{
        if(allocated==used){
            allocated=allocated?2*allocated:4096;
            pool=realloc(pool,allocated*sizeof(item));OK(pool);
        }
        if(byteroom<bytesused+need){
            byteroom=bytesused+need+16777216;
            storage=realloc(storage,byteroom);OK(storage);
        }
        if(need)memcpy(storage+bytesused,buf,need);
        bytesused+=need;
        pool[used++]=y;
    }
    free(buf);
}
static void readlist(char *file,char *data,int second){
    FILE *G=fopen(file,"rb"),*D=fopen(data,"rb");OK(G&&D);
    int current;
    int next=fscanf(D,"%d",&current);
    char s[128];idx=0;full=weighted=0;
    while(fgets(s,sizeof(s),G)){
        decode(s);OK(block());nr=0;
        while(next==1&&current==idx){
            if(nr==room){
                room=room?room*2:64;pts=realloc(pts,room*sizeof(point));
                rep=realloc(rep,room);OK(pts&&rep);
            }
            int d;OK(fscanf(D,"%d",&d)==1&&d>1&&d<=255);
            pts[nr].w[m]=d;
            for(int i=0;i<m;i++){
                int x;OK(fscanf(D,"%d",&x)==1&&x>=1&&x<=d);
                pts[nr].w[i]=(unsigned char)x;
            }
            nr++;
            next=fscanf(D,"%d",&current);
        }
        OK(next==EOF||(next==1&&current>idx));
        compare_group(second);
        idx++;
    }
    OK(idx>0&&feof(G)&&feof(D)&&!ferror(D)&&!ferror(G)&&next==EOF);
    OK(fclose(G)==0&&fclose(D)==0);
    printf("LIST n=%d k=%d file=%s supports=%d full=%"PRIu64" orbits=%"PRIu64"\n",
           n,k,file,idx,full,weighted);
    fflush(stdout);
}
int main(int argc,char **argv){
    OK(argc==7);
    n=atoi(argv[1]);k=atoi(argv[2]);m=n+k;
    OK(5<=n&&n<=N&&m<=M&&k>=3);all=B(n)-1;
    readlist(argv[3],argv[4],0);
    qsort(pool,used,sizeof(item),keycmp);
    for(size_t i=1;i<used;i++)OK(keycmp(&pool[i-1],&pool[i])<0);
    u64 total=full,classes=weighted;
    readlist(argv[5],argv[6],1);
    OK(total==full&&classes==weighted&&(size_t)idx==used);
    for(size_t i=0;i<used;i++)OK(pool[i].matched);
    printf("EXACT_MATCH n=%d k=%d supports=%zu full=%"PRIu64" orbits=%"PRIu64"\n",
           n,k,used,full,weighted);
    free(storage);free(pool);free(pts);free(rep);
    return 0;
}
