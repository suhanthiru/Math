/* Search-only. Enumerate all superbalanced H masks over U6 up to its 72 relabelings. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef uint32_t mask;
static inline int num(mask a){return __builtin_popcount(a);}
EXPORT int u6(long long *st,int nm,const mask *oldL,const int *oldR,int nt,const mask *trio,const int *Rinfo,const mask *deg,const mask *forsym,int limit,int *res,int d,int slack){
    int n=0;
    int A[6];
    mask *con=malloc((1<<23)*sizeof(mask)/32);
    if(!con)return -1;
    for(int i=0;i<(1<<18);i++)con[i]=0;
    for(mask x=0;x<(1<<23);x++){
        if(con[x>>5]>>(x&31)&1)continue;
        ++st[0];
        for(int j=0;j<72;j++){
            mask y=0;
            for(mask v=x;v;v&=v-1)y|=1U<<forsym[j*23+__builtin_ctz(v)];
            con[y>>5]|=1U<<(y&31);
        }
        int t=num(x),sum=-t;
        for(int i=0;i<6;i++){
            A[i]=num(x&deg[i])+(i==d?slack:0);
            sum+=A[i];
        }
        for(int u=0;u<=3;u++){
            int r=sum-5*u;
            if(r<0||r>18||r%3)continue;
            for(int j=0;j<64;j++){
                if(num(j)*3!=r)continue;
                ++st[1];
                int y[13],g=1;y[12]=u;
                for(int i=0;i<6;i++){
                    y[i]=A[i]-u-num(j&deg[6+i]);
                    if(y[i]<0||y[i]>4){g=0;break;}
                    y[6+i]=(j>>i)&1;
                }
                if(!g)continue;
                ++st[2];
                for(int k=0;k<nm;k++){
                    int a=num(oldL[k]&x);
                    int b=0;
                    for(int i=0;i<13;i++)if(oldR[k*13+i])b+=y[i];
                    if(b<a){g=0;break;}
                }
                if(!g)continue;
                ++st[3];
                /* inequality against fractional forced points, in half units */
                for(int k=0;k<nt;k++){
                    int a=2*num(trio[k]&x),b=0;
                    for(int i=0;i<13;i++){
                        int p=2*y[i],q=Rinfo[k*13+i];
                        b+=p<q?p:q;
                    }
                    if(b<a){g=0;break;}
                }
                if(!g)continue;
                ++st[4];
                if(n>=limit){free(con);return -2;}
                res[n*14]=x;
                for(int i=0;i<13;i++)res[n*14+1+i]=y[i];
                ++n;
            }
        }
    }
    free(con);
    return n;
}
