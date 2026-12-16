/* Numerical separation on triangles of three ordered layers. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int B=512;
static int tt[B];
static vector<int> sub[B];
static int allowed[2][B][B];
static void init(){
    static bool done=false;
    if(done)return;
    done=true;
    for(int x=0;x<B;x++){
        for(int u=x;;u=(u-1)&x){sub[x].push_back(u);if(!u)break;}
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
            if(x>>(3*i+j)&1)tt[x]|=1<<(3*j+i);
    }
    for(int s=0;s<2;s++){
        uint64_t count=0;
        for(int x=0;x<B;x++)for(int y=0;y<B;y++){
            int mask=511;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(x>>(3*i+j)&1)
            for(int k=0;k<3;k++)if(y>>(3*i+k)&1){
                bool isolated=(i==j&&i==k);
                bool fork=((j-i+3)%3==1&&(k-i+3)%3==1)
                       ||((i-j+3)%3==1&&(k-j+3)%3==s+1)
                       ||((i-k+3)%3==1&&(j-k+3)%3==s+1);
                if(!isolated&&!fork)mask&=~(1<<(3*j+k));
            }
            allowed[s][x][y]=mask;
            count+=sub[mask].size();
        }
        assert(count==24300704);
    }
}
extern "C" void price(const double *S,int* code,double *val){
    init();
    for(int sign=0;sign<2;sign++){
        const double *m=S+B*B*sign;
        vector<double> refl(B*B);
        for(int b=0;b<B;b++)for(int z=0;z<B;z++)
            refl[B*b+z]=m[B*tt[b]+tt[z]];
        for(int x=0;x<B;x++)for(int y=0;y<B;y++){
            const double *u=m+tt[x]*B,*v=&refl[y*B];
            double best=-1e100;int w=-1;
            for(int z:sub[allowed[sign][x][y]]){
                double a=u[z]+v[z];
                if(a>best){best=a;w=z;}
            }
            int t=(sign*B+x)*B+y;
            code[t]=w;
            val[t]=S[x*B+y]+best;
        }
    }
}
extern "C" void countmask(int* out){
    init();
    copy_n(&allowed[0][0][0],B*B*2,out);
}
