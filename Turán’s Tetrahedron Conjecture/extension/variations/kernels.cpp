// Numerical discovery only. Independent exact verifiers use plain integer arithmetic.
#include <array>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <vector>
#include <cstring>
#include <thread>
#include <numeric>
#include <immintrin.h>
using namespace std;
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
using u64=uint64_t;
using u32=uint32_t;
static inline int pop(u64 a){return __builtin_popcountll(a);}
static inline int bit(u64 a){return __builtin_ctzll(a);}
static inline int c2(int j){return j*(j-1)/2;}
static inline int c3(int k){return k*(k-1)*(k-2)/6;}
static inline u64 t(int i,int j,int k){
    if(i>j)swap(i,j);if(j>k)swap(j,k);if(i>j)swap(i,j);
    return u64(1)<<(i+c2(j)+c3(k));
}
static inline u32 take(u64 h,u64 mask){
#ifdef __BMI2__
    return _pext_u64(h,mask);
#else
    u32 out=0,b=1;
    for(;mask;mask&=mask-1,b<<=1) if((mask&-mask)&h)out|=b;
    return out;
#endif
}
struct Roots {
    int r[7]{},s[7]{},k,l;
    u64 in=0,links[5]{},cross[5][5]{},outside=0;
    Roots()=default;
    Roots(int set):k(0),l(0){
        for(int i=0;i<7;i++){
            if(set>>i&1)r[k++]=i;
            else s[l++]=i;
        }
        for(int i=0;i<k;i++)for(int j=0;j<i;j++)for(int a=0;a<j;a++)in|=t(r[a],r[j],r[i]);
        for(int i=0;i<l;i++)for(int j=0;j<i;j++)for(int a=0;a<j;a++)outside|=t(s[a],s[j],s[i]);
        for(int v=0;v<min(l,5);v++) {
            for(int i=0;i<k;i++)for(int j=0;j<i;j++)links[v]|=t(s[v],r[j],r[i]);
            for(int w=0;w<v;w++){
                for(int i=0;i<k;i++)cross[v][w]|=t(r[i],s[v],s[w]);
                cross[w][v]=cross[v][w];
            }
        }
    }
};
static vector<Roots> atlas[7];
API void initialize(){
    for(int set=1;set<127;set++)atlas[pop(set)].emplace_back(set);
}
API void evaluate4(int n,const u64* h,u32* out){
    // For each unordered pair x,y outside four roots: first Qp/edge term
    // with their links; then correction for g_i f(x), g_i f(y).
    for(int a=0;a<n;a++){
        u64 H=h[a];
        for(auto& r:atlas[4]){
            u32 j=take(H,r.in),l[3],m[3];
            for(int i=0;i<3;i++){
                l[i]=take(H,r.links[i]);
                m[i]=take(H,r.cross[(i+1)%3][(i+2)%3]);
            }
            u32 b=(H&r.outside)?(1<<16):0;
            for(int i=0;i<3;i++){
                int x=(i+1)%3,y=(i+2)%3;
                *out++=j+(l[x]<<4)+(l[y]<<10)+b;
                *out++=j+(l[i]<<4)+(m[x]<<10)+(m[y]<<14)+(1<<17);
            }
        }
    }
}
API void evaluate5(int n,const u64* h,uint16_t* out){
    for(int a=0;a<n;a++)for(auto&r:atlas[5]){
        *out++=take(h[a],r.in)+(take(h[a],r.cross[0][1])<<10);
    }
}
API void evaluate6(int n,const u64* h,u32* out,const u32* lut,const uint16_t* linkperms){
    // lut stores [canonical class index << 10 | permutation index].
    for(int a=0;a<n;a++)for(auto&r:atlas[6]){
        u32 idx=lut[take(h[a],r.in)],link=take(h[a],r.links[0]);
        *out++=((idx>>10)<<15)+linkperms[(idx&1023)*32768+link];
    }
}
// 2-root, 2-slot Hessian. Every outside pair ordered as (base, witness).
// Each row contains 21 * 60 unordered splits into two ordered extensions
// and a last independent vertex, plus 21 * 60 cross terms encoded in parallel.
API void evaluate2(int n,const u64* h,uint16_t* out){
    for(int a=0;a<n;a++)for(auto&r:atlas[2]){
        u64 H=h[a];
        int f[5][5],g[5][5];
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j){
            g[i][j]=take(H,r.cross[i][j]);
            f[i][j]=int(!!(H&r.links[i]))+2*int(!!(H&r.links[j]))+4*g[i][j];
        }
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)for(int v=0;v<5;v++)if(v!=i&&v!=j){
            int k=10-i-j-v;
            int mask=31^(1<<i)^(1<<j)^(1<<v);
            int x=bit(mask),y=k-x;
            int e=bool(H&t(r.s[i],r.s[j],r.s[v]))<<8;
            *out++=f[i][x]+(f[j][y]<<4)+e;
            *out++=f[i][y]+(f[j][x]<<4)+e;
        }
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(j!=i)for(int k=0;k<5;k++)if(k!=i&&k!=j){
            int e=!!(H&r.links[k]);
            *out++=512+f[i][j]+(g[i][k]<<4)+(e<<6);
        }
    }
}
template<class T> static void sum_rows(int n,int k,const T* idx,const double* v,double* out){
    for(int i=0;i<n;i++){
        double s=0;
        for(int j=0;j<k;j++)s+=v[*idx++];
        out[i]=s;
    }
}
template<class T> static void sum_cols(int n,int k,const T* idx,const double* w,double* out){
    for(int i=0;i<n;i++){
        double s=w[i];
        if(!s){idx+=k;continue;}
        for(int j=0;j<k;j++)out[*idx++]+=s;
    }
}
API void rows32(int n,int k,const u32* idx,const double* v,double* out){sum_rows(n,k,idx,v,out);}
API void cols32(int n,int k,const u32* idx,const double* v,double* out){sum_cols(n,k,idx,v,out);}
API void rows16(int n,int k,const uint16_t* idx,const double* v,double* out){sum_rows(n,k,idx,v,out);}
API void cols16(int n,int k,const uint16_t* idx,const double* v,double* out){sum_cols(n,k,idx,v,out);}
API void counts16(int n,int k,const uint16_t* idx,int m,uint16_t* out){
    for(int i=0;i<n;i++){
        for(int j=0;j<k;j++)out[*idx++]++;
        out+=m;
    }
}
API void many_cols(int n,int k,const u32* idx,const double* table,int m,double* out){
    for(int i=0;i<n;i++){
        for(int j=0;j<k;j++){
            const double* row=table+size_t(*idx++)*m;
            for(int l=0;l<m;l++)out[l]+=row[l];
        }
        out+=m;
    }
}
