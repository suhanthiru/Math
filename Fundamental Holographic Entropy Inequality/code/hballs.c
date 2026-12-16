/* Optional search accelerator for a relatively large folded output box */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define EXP __declspec(dllexport)
#else
#define EXP
#endif
typedef uint64_t W;
EXP int build_balls(int m,int nw,const W *P,int top,unsigned used,W *balls){
    int width=(m+63)/64;
    for (int i=0;i<m;i++){
        for (int j=0;j<m;j++){
            int d=0;
            for (int k=0;k<nw;k++)d+=__builtin_popcountll(P[i*nw+k]^P[j*nw+k]);
            if(d>top)continue;
            for (int t=d;t<=top;t++)if((used>>t)&1)
                balls[((size_t)t*m+i)*width+(j>>6)]|=(W)1<<(j&63);
        }
    }
    return 0;
}
EXP int build_pins(int n,int w,int h,int stride,const int *dist,const W *A,W *out,int *C){
    int empty=0;
    for (int i=0;i<n;i++){
        W *row=out+(size_t)i*w;
        int mass=0;
        memcpy(row,A+(size_t)dist[h*i]*w,sizeof(W)*w);
        for (int r=1;r<h;r++){
            int d=dist[h*i+r];
            const W *b=A+((size_t)r*stride+d)*w;
            for(int k=0;k<w;k++)row[k]&=b[k];
        }
        for(int k=0;k<w;k++)mass+=__builtin_popcountll(row[k]);
        C[i]=mass;
        if(!mass)empty++;
    }
    return empty;
}
