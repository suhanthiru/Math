/* Compute additional ambient pairs not routed through an immediate neighbour. */
#include <stdint.h>
#include <stdlib.h>
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef uint64_t word;
static inline int dist(word a,word b) {return __builtin_popcountll(a^b);}
EXPORT int enumerate(int k,int n,int *ids,const word *input,const word *labels,
                    const int *start,const int *sizes,const int *dom,
                    int *edges,int cap,long long *stats,int cutoff){
    int *ri=calloc(1<<k,sizeof(int));int *nb=calloc(n,sizeof(int));
    if(!ri||!nb||k>25)return -1;
    for(int j=0;j<n;j++)ri[ids[j]]=j+1;
    for(int j=0;j<n;j++)for(int t=0;t<k;t++)if(ri[ids[j]^(1<<t)])nb[j]|=1<<t;
    int count=0;long long steps=0,pairs=0,checks=0;
    for(int j=0;j<n;j++){
        int a=ids[j],v=((1<<k)-1)^nb[j];
        for(int q=v;q;q=(q-1)&v){
            ++steps;
            int b=a^q;
            if(b<=a)continue;
            int l=ri[b]-1;
            if(l<0 || (nb[l]&q))continue;
            ++pairs;
            int d=dist(input[j],input[l]);
            if(d>cutoff)continue;
            int ok=0;
            for(int u=0;u<sizes[j]&&!ok;u++){
                word z=labels[dom[start[j]+u]];
                for(int h=0;h<sizes[l];h++){
                    checks++;
                    if(dist(z,labels[dom[start[l]+h]])>d){ok=1;break;}
                }
            }
            if(ok){
                if(count<cap){edges[3*count]=j;edges[3*count+1]=l;edges[3*count+2]=d;}
                if(++count>cap)goto done;
            }
        }
    }
    done:
    stats[0]=steps;stats[1]=pairs;stats[2]=checks;
    free(ri);free(nb);return count;
}
