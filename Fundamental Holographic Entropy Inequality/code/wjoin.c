#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
typedef struct { u64 a,b,c,d; } root;
static inline int val(u64 x, int *t){
    int y=0;
    while (x){
        y+=t[x&255];
        x>>=8;t+=256;
    }
    return y;
}
__declspec(dllexport) int hit(int n,int start,root *X,int *q,int *v,int *ret){
    // Both objectives are integer weighted sums on the active coordinates.
    for(int i=start;i<n;i++){
        root p=X[i];
        for(int j=0;j<i;j++){
            root r=X[j];
            u64 left=((p.a&r.b)|(p.b&r.a)),right=(p.c&r.d)|(p.d&r.c);
            if (!(left|right))continue;
            int s=val(left,q)+val(right,q+2048);
            if(s>0)continue;
            if(s==0 && !(val(left,v)+val(right,v+2048)))continue;
            ret[0]=i;ret[1]=j;
            return s<0?-1:1;
        }
    }
    return 0;
}
__declspec(dllexport) int hitmask(int n,int start,root *X,u64 *pos,u64 *neg,int *v,int *ret){
    for(int i=start;i<n;i++){
        root p=X[i];
        for(int j=0;j<i;j++){
            root r=X[j];
            u64 left=((p.a&r.b)|(p.b&r.a)),right=(p.c&r.d)|(p.d&r.c);
            if (!(left|right))continue;
            int s=__builtin_popcountll(left&pos[0])+__builtin_popcountll(left&pos[1])+
                __builtin_popcountll(right&pos[2])+__builtin_popcountll(right&pos[3])-
                __builtin_popcountll(left&neg[0])-__builtin_popcountll(left&neg[1])-
                __builtin_popcountll(right&neg[2])-__builtin_popcountll(right&neg[3]);
            if(s>0)continue;
            if(s==0 && !(val(left,v)+val(right,v+2048)))continue;
            ret[0]=i;ret[1]=j;return s<0?-1:1;
        }
    }
    return 0;
}
