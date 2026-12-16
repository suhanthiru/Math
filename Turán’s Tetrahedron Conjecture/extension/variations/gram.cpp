#include "kernels.cpp"
// Unordered flag pairs, one simultaneous ordering of the roots per split.
// A table in Python assigns index zero to the first flag of the first block.
// A dense orbit index LUT is applied per event.
struct Small {u64 in,link;};
static Small singles[7][20];
static void single_data(){
    for(int i=0;i<7;i++){
        int l=0;
        for(int m=1;m<128;m++)if(pop(m)==3&&!(m>>i&1)){
            Roots r(m);
            u64 lk=0;
            for(int a=0;a<3;a++)for(int b=0;b<a;b++)lk|=t(r.r[a],r.r[b],i);
            singles[i][l++]={r.in,lk};
        }
        assert(l==20);
    }
}
static int sf(u64 h,int i,int u){
    auto& r=singles[i][u];
    return pop(h&r.link)+4*!!(h&r.in);
}
static int tf(u64 h,const Roots&r,int a,int b){
    return take(h,r.links[a])+(take(h,r.links[b])<<3)+(take(h,r.cross[a][b])<<6);
}
API void grams1(int n,const u64* h,u32* out,const u32* lut){
    single_data();
    for(int s=0;s<n;s++)for(int v=0;v<7;v++)for(int i=0;i<10;i++){
        *out++=lut[8*sf(h[s],v,i)+sf(h[s],v,19-i)];
    }
}
API void grams3(int n,const u64* h,u32* out,const u32* lut){
    for(int s=0;s<n;s++)for(auto&r:atlas[3]){
        u64 H=h[s];auto tab=lut+262144*!!(H&r.in);
        for(int i=1;i<4;i++){
            int other=14^(1<<i),a=bit(other),b=6-i-a;
            *out++=tab[512*tf(H,r,0,i)+tf(H,r,a,b)];
        }
    }
}
API void grams5(int n,const u64* h,u32* out,const u64* lut,const u32* pairtab){
    for(int s=0;s<n;s++)for(auto&r:atlas[5]){
        u64 H=h[s];auto tab=lut+1024*take(H,r.in);
        u64 a=tab[take(H,r.links[0])],b=tab[take(H,r.links[1])];
        *out++=pairtab[(a>>10)+(b&1023)];
    }
}
API void product(double* out,int n,const int* indptr,const int* indices,const double* data,const double* metric,int N){
    for(int j=0;j<n;j++){
        int lo=indptr[j],hi=indptr[j+1];
        for(int k=lo;k<hi;k++){
            int u=indices[k];
            auto p=metric+size_t(j)*N;
            auto y=out+size_t(u)*N;
            double d=data[k];
            for(int i=0;i<N;i++)y[i]+=d*p[i];
        }
    }
}
