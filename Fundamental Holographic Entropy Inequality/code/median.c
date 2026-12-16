/* Forced medians of pairwise tight triples. */
#include <stdint.h>
#include <stdlib.h>
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef uint64_t word;
typedef struct {word x,y;} node;
static inline word med(word a,word b,word c){return (a&b)|(c&(a|b));}
static inline word mix(word a){
    a^=a>>30; a*=0xbf58476d1ce4e5b9ULL;
    a^=a>>27; a*=0x94d049bb133111ebULL;
    return a^(a>>31);
}
static int lookup(node p,node *a,int *ht,int mask){
    int j=(int)(mix(p.x+mix(p.y))&mask);
    while(ht[j]>0){
        node q=a[ht[j]-1];
        if(p.x==q.x&&p.y==q.y)break;
        j=(j+1)&mask;
    }
    return j;
}
static inline int weight(word x,const int *w){
    int z=0;
    for(int i=0;i<8;i++){z+=w[256*i+(x&255)];x>>=8;}
    return z;
}
static int search_med(int n,int cap,node *P,int *parents,int *fail,word *stats,const int *wx,const int *wy){
    int len=1;
    while(len<cap*4)len<<=1;
    int *tab=calloc(len,sizeof(int));int w=(cap+63)/64;
    word *nb=calloc((size_t)w*cap,sizeof(word));
    if(!tab||!nb)return -3;
    for(int i=0;i<n;i++)tab[lookup(P[i],P,tab,len-1)]=i+1;
    int m=n,s=0;
    word edges=0,triples=0;
    for(int i=0;i<m;i++){
        node a=P[i];word *v=nb+(size_t)i*w;
        for(int j=0;j<i;j++){
            node b=P[j];
            int d=wx?weight(a.x^b.x,wx)-weight(a.y^b.y,wy):__builtin_popcountll(a.x^b.x)-__builtin_popcountll(a.y^b.y);
            if(d<0){
                fail[0]=i;fail[1]=j;fail[2]=d;s=-1;
                goto done;
            }
            if(d>0)continue;
            edges++;
            v[j/64]|=1ULL<<(j%64);
            word *u=nb+(size_t)j*w;
            for(int l=0;l<(j+63)/64;l++){
                word z=u[l]&v[l];
                while(z){
                    int k=64*l+__builtin_ctzll(z);z&=z-1;
                    node c=P[k];triples++;
                    node d={med(a.x,b.x,c.x),med(a.y,b.y,c.y)};
                    int h=lookup(d,P,tab,len-1);
                    if(!tab[h]){
                        if(m==cap){s=-2;goto done;}
                        P[m]=d;tab[h]=m+1;
                        parents[m*3]=i;parents[m*3+1]=j;parents[m*3+2]=k;
                        ++m;
                    }
                }
            }
        }
    }
done:
    stats[0]=m;stats[1]=edges;stats[2]=triples;
    free(tab);free(nb);
    return s;
}
EXPORT int close_medians(int n,int cap,node *P,int *parents,int *fail,word *stats){
    return search_med(n,cap,P,parents,fail,stats,NULL,NULL);
}
EXPORT int weighted_medians(int n,int cap,node *P,int *parents,int *fail,word *stats,const int *wx,const int *wy){
    return search_med(n,cap,P,parents,fail,stats,wx,wy);
}
