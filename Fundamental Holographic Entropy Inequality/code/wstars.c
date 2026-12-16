#include <stdint.h>
#include <string.h>
typedef uint64_t u;
typedef struct {u x,lo,hi;} word;
static inline int dist(word w,word v){
    return 2*__builtin_popcountll(w.x^v.x)-__builtin_popcountll(w.lo^v.lo)-__builtin_popcountll(w.hi^v.hi);
}
static inline int rankpoint(u *bits,int m,u target,u frac,u full){
    u a=0,b=0,c=0,d=0;
    for(int i=0;i<m;i++){
        u z=bits[i];
        b|=a&z;a|=z;
        d|=c&~z;c|=~z;
    }
    return !(((target|frac)&~b)|((~target|frac)&~d)) || !(( ((target|frac)&~b)|((~target|frac)&~d) )&full);
}
__declspec(dllexport) int screen(int n,int m,word *X,word *P,u *J,u *bits,u *frac,u full,int *count,int *keep,int *ptr,int *rows,int cap){
    int w=0,c=0;
    u A[7000];int S[7000];
    if(m>6999)return -1;
    ptr[0]=0;
    for(int i=0;i<n;i++){
        int k=0;
        word x=X[i];
        for(int j=0;j<m;j++){
            int d=dist(x,P[j]);
            if(d<0)return -2;
            if(!d){S[k]=j;A[k++]=J[j];}
        }
        count[i]=k;
        if(k<3)continue;
        u t=bits[i],f=frac[i];
        if(!rankpoint(A,k,t,f,full))continue;
        if(w+k>cap)return -3;
        keep[c]=i;
        memcpy(rows+w,S,k*sizeof(int));w+=k;ptr[++c]=w;
    }
    return c;
}
