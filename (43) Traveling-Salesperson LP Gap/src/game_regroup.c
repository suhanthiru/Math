/* Permit arbitrary repartition into triples before the move.
   A matching of eight odd rows is admissible when its four pairwise
   differences are exactly the multiset of available even rows. */
#define main fixed_group_main
#include "color_game.c"
#undef main
typedef struct {
    int x,y;
    byte p[M],s[M];
} variant;
typedef struct {
    int len;
    variant *list;
} variants;
static variants *groups;
static int idx[1<<Q],seq[2*Q],oddrow[2*Q],evens[1<<(2*Q)];
static int label_order(side a, byte *map){
    int rank[Q];
    for(int i=0;i<Q;i++){
        rank[i]=0;
        for(int j=0;j<Q;j++)rank[i]+=a.v[j]<a.v[i] || (a.v[j]==a.v[i]&&j<i);
    }
    for(int i=0;i<nm;i++){
        int u=0;
        for(int j=0;j<Q;j++)if(marks[i]>>j&1)u|=1<<rank[j];
        map[i]=idx[u];
    }
    return id(a);
}
static void partition(variants *target,int i,int rest){
    if(!rest){
        side a,b;
        for(int j=0;j<Q;j++){
            int x=0,y=0;
            for(int k=0;k<2*Q;k++){
                x|=((seq[k]>>j)&1)<<k;
                y|=((seq[k]>>(j+Q))&1)<<k;
            }
            a.v[j]=x;b.v[j]=y;
        }
        variant h;
        h.x=label_order(a,h.p);
        h.y=label_order(b,h.s);
        for(int j=0;j<target->len;j++){
            variant *t=&target->list[j];
            if(t->x==h.x && t->y==h.y && !memcmp(t->p,h.p,nm)&&!memcmp(t->s,h.s,nm))return;
        }
        ENSURE(target->len<105);
        target->list[target->len++]=h;
        return;
    }
    int j=__builtin_ctz((unsigned)rest);
    rest^=1<<j;seq[i]=oddrow[j];
    for(int h=rest;h;h&=h-1){
        int k=__builtin_ctz((unsigned)h);
        int b=oddrow[j]^oddrow[k];
        if(evens[b]){
            evens[b]--;seq[i+1]=oddrow[k];
            partition(target,i+2,rest^(1<<k));
            evens[b]++;
        }
    }
}
static void tables(void){
    for(int i=0;i<nm;i++)idx[marks[i]]=i;
    groups=calloc(orbits+1,sizeof(variants));ENSURE(groups);
    long long total=0;
    for(int i=1;i<=orbits;i++){
        int p=rep[i];
        side a=sides[p/count],b=sides[p%count];
        memset(evens,0,sizeof(evens));
        for(int j=0;j<2*Q;j++){
            int r=0;for(int k=0;k<Q;k++)
                r|=((a.v[k]>>j&1)<<k)|((b.v[k]>>j&1)<<(k+Q));
            oddrow[j]=r;
            if(j&1)evens[r^oddrow[j-1]]++;
        }
        variants *t=&groups[i];
        t->list=calloc(105,sizeof(variant));ENSURE(t->list);
        partition(t,0,(1<<(2*Q))-1);
        ENSURE(t->len>0);
        t->list=realloc(t->list,t->len*sizeof(variant));ENSURE(t->list);
        total+=t->len;
    }
    printf("variants=%lld\n",total);
}
static int flexible(int k){
    const variants *t=&groups[k];
    for(int i=0;i<nm;i++)for(int j=0;j<nm;j++){
        int s=nset[i],u=nset[j],v=s<u?s:u,goal=(1<<(v+1))-1;
        for(int z=0;z<t->len && goal;z++){
            const variant *h=&t->list[z];
            const byte *x=choice[h->x][h->p[i]],*y=choice[h->y][h->s[j]];
            for(int l=0;l<kcnt && goal;l++)goal&=~combo[s][u][x[l]][y[l]];
        }
        if(goal)return 0;
    }
    return 1;
}
int main(int argc,char **argv){
    ENSURE(argc==2);
    clock_t start=clock();
    setup();group();tables();
    int n=count*count;
    memset(win,1,n);
    for(int round=1;;round++){
        memcpy(prev,win,n);
        extensions();
        int alive=0,classes=0,removed=0;
        for(int i=1;i<=orbits;i++){
            int u=rep[i];
            if(win[u]&&!flexible(i))win[u]=0;
            classes+=win[u];
        }
        for(int i=0;i<n;i++){
            win[i]=win[rep[orbit[i]]];
            alive+=win[i];removed+=prev[i]-win[i];
        }
        printf("REGROUP round=%d alive=%d orbits=%d removed=%d root=%d elapsed=%.3f\n",
               round,alive,classes,removed,win[init],(double)(clock()-start)/CLOCKS_PER_SEC);
        fflush(stdout);
        if(!win[init])return 2;
        if(!removed)break;
    }
    FILE *O=fopen(argv[1],"wb");ENSURE(O);
    for(int i=0;i<count;i++){
        for(int j=0;j<Q;j++)fprintf(O,"%d ",sides[i].v[j]);
        for(int j=0;j<count;j++)putc('0'+win[i*count+j],O);
        putc('\n',O);
    }
    ENSURE(!fclose(O));return 0;
}
