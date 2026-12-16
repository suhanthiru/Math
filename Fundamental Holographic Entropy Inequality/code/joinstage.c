#include <stdint.h>
typedef uint64_t u;
typedef struct{u a,b;} state;
static inline u delta(state x,state y){
    return (x.a&y.b)|(x.b&y.a);
}
static inline int pc(u x){return __builtin_popcountll(x);}
static inline int val(u x, int *t){
    int r=0;
    while(x){r+=t[x&255]; x>>=8;t+=256;}
    return r;
}
__declspec(dllexport) int step(int n,int start,state *D,state *P,u *weights,int *value,int *ret){
    u w1=weights[0],w2=weights[1],w3=weights[2],w4=weights[3],w5=weights[4],w6=weights[5];
    for(int i=start;i<n;i++){
        state a=D[i],b=P[i];
        for(int j=0;j<i;j++){
            u y=delta(a,D[j]);
            if(!y)continue;
            u t=delta(b,P[j]);
            int q=pc(t&w1)-pc(t&w2)+2*(pc(t&w3)-pc(t&w4))+4*(pc(t&w5)-pc(t&w6));
            if(q>0)continue;
            if(!val(y,value))continue;
            ret[0]=i;ret[1]=j;
            return q<0?-1:1;
        }
    }
    return 0;
}
// Compare two batches of profiles, pregrouped by derivative behavior.
__declspec(dllexport) int strips(int n,int start,int *offs,state *D,state *P,u *weights,int *value,int *ret){
    u w1=weights[0],w2=weights[1],w3=weights[2],w4=weights[3],w5=weights[4],w6=weights[5];
    for(int i=start;i<n;i++){
        state a=D[i];
        for(int j=0;j<i;j++){
            u y=delta(a,D[j]);
            if(!y||!val(y,value))continue;
            for(int k=offs[i];k<offs[i+1];k++){
                state b=P[k];
                for(int m=offs[j];m<offs[j+1];m++){
                    u t=delta(b,P[m]);
                    int q=pc(t&w1)-pc(t&w2)+2*(pc(t&w3)-pc(t&w4))+4*(pc(t&w5)-pc(t&w6));
                    if(q>0)continue;
                    ret[0]=k;ret[1]=m;
                    return q<0?-1:1;
                }
            }
        }
    }
    return 0;
}
