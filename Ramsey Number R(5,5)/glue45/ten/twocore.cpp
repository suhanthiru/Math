// Two vertices of weight >1. Split at those vertices and take a Schur
// complement of all paths. Test the determinant square class. Surviving
// lists are obligations for further checks, not certificates of existence.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
#ifdef NDEBUG
#error This calculation requires assertions
#endif
using u64=uint64_t;
constexpr int K=40;
constexpr int L=43;
struct Field{
    int p;int qr[1024];
    int d[44],inv[44],cross[44];
    int norm(int x)const{return (x%p+p)%p;}
    int power(int x,int z)const{
        int q=1;x=norm(x);
        for(;z;z>>=1){if(z&1)q=q*x%p;x=x*x%p;}
        return q;
    }
    bool init(int m){
        for(int k=2;k*k<=m;k++)if(m%k==0)return false;
        p=m;assert(m>53&&p<1024);
        if(power(37*53,(p-1)/2)!=1)return false;
        d[0]=1;d[1]=45;
        for(int k=2;k<=L;k++)if(!(d[k]=norm(45*d[k-1]-16*d[k-2])))return false;
        for(int k=1;k<=L;k++){
            inv[k]=power(d[k],p-2);assert(inv[k]*d[k]%p==1);
            cross[k]=norm(power(-4,k-1)*((k*(k+1)/2)%2?-1:1));
        }
        for(int j=0;j<p;j++)qr[j]=1;
        for(int j=0;j<p;j++)qr[j*j%p]=0;
        qr[0]=2;
        return true;
    }
};
Field fields[K];u64 par45=0;
struct Profile {
    // x diagonal correction, y mutual correction (bridge lists only).
    array<int16_t,K> x{},y{};
    u64 negative=0;
    int order=0, count=0, shift=0, free=0;
    array<int8_t,L> code{}; // k internal vertices, signed at the first link
};
template<bool bridge> Profile branch(int k,int sign){
    Profile a;
    a.order=k;a.count=1;a.code[0]=int8_t(k*sign);
    if(k%2==0)a.shift=sign;else if(bridge)a.free=1;
    for(int i=0;i<K;i++){
        auto &f=fields[i];
        const int t=f.cross[k]*(k%2?1:sign);
        if constexpr(bridge){
            a.x[i]=int16_t(f.norm(16*f.d[k-1]*f.inv[k]));
            a.y[i]=int16_t(f.norm(16*t*f.inv[k]));
        }else{
            a.x[i]=int16_t(f.norm(32*(f.d[k-1]+t)*f.inv[k]));
        }
        if(f.qr[f.d[k]])a.negative|=u64(1)<<i;
    }
    return a;
}
template<bool bridge> Profile append(const Profile& a,const Profile& x){
    Profile b=a;
    b.code[b.count++]=x.code[0];b.order+=x.order;
    b.shift+=x.shift;b.free+=x.free;b.negative^=x.negative;
    for(int i=0;i<K;i++){
        int p=fields[i].p;
        int u=a.x[i]+x.x[i];b.x[i]=int16_t(u>=p?u-p:u);
        if constexpr(bridge){int v=a.y[i]+x.y[i];b.y[i]=int16_t(v>=p?v-p:v);}
    }
    return b;
}
template<bool bridge,class F> void build(const Profile& a,const vector<Profile>& choices,
        int start,int limit,F& out){
    out(a);
    for(int i=start;i<int(choices.size());i++){
        if(a.order+choices[i].order>limit)break;
        Profile b=append<bridge>(a,choices[i]);
        build<bridge>(b,choices,i,limit,out);
    }
}
template<bool bridge> vector<Profile> parts(){
    vector<Profile> choices;
    for(int k=bridge?1:2;k<=L;k++){
        choices.push_back(branch<bridge>(k,1));
        if(k%2==0)choices.push_back(branch<bridge>(k,-1));
    }
    return choices;
}
struct Stats{
    u64 total=0,eligible=0,open=0;
    array<u64,K> by{};
    void add(const Stats& v){
        total+=v.total;eligible+=v.eligible;open+=v.open;
        for(int i=0;i<K;i++)by[i]+=v.by[i];
    }
};
struct Run{
    ofstream out;
    Stats stats;
    array<vector<Profile>,22> loops,bridges;
    int lo,hi;
    Run(string dest,int a,int b):out(dest),lo(a),hi(b){
        assert(out&&lo>=0&&hi<=44&&hi>lo);
    }
    void record(const Profile& a,const Profile& b,const Profile& c,int e){
        stats.open++;
        out<<e;
        for(auto x:{&a,&b,&c}){
            out<<' '<<x->count;
            for(int i=0;i<x->count;i++)out<<' '<<int(x->code[i]);
        }
        out<<'\n';
    }
    void test(const Profile& a,const Profile& b,const Profile& c){
        stats.total++;
        const int t=b.shift-a.shift;
        if(abs(t)>c.free||((t+c.free)&1))return;
        const int e=-a.shift-b.shift-c.shift;
        if(e < -6 || e>3)return;
        if(2*min(a.count,b.count)+c.count+abs(e)<4)return;
        stats.eligible++;
        u64 neg=a.negative^b.negative^c.negative;
        if((a.order+b.order+c.order)&1)neg^=par45;
        for(int i=0;i<K;i++){
            auto &f=fields[i];
            const int u=45-a.x[i]-c.x[i],v=45-b.x[i]-c.x[i],w=4*e-c.y[i];
            const int r=(u*v-w*w)%f.p;
            const int q=f.qr[r<0?r+f.p:r];
            if(q==int(1^((neg>>i)&1))){stats.by[i]++;return;}
        }
        record(a,b,c,e);
    }
    // Sort the two endpoint descriptions by size and generation index.
    void maxloop(const Profile& b,int number){
        int n=b.order;if(n<lo||n>=hi)return;
        int cap=min(n,L-n);assert(cap<=21);
        for(int i=0;i<=cap;i++){
            int limit=(i==n)?number+1:int(loops[i].size());
            for(int j=0;j<=min(n,L-n-i);j++){
                for(int u=0;u<limit;u++){
                    auto &a=loops[i][u];
                    for(const auto& c:bridges[j])test(a,b,c);
                }
            }
        }
    }
    void maxbridge(const Profile& c){
        int n=c.order;if(n<lo||n>=hi)return;
        int cap=min(n-1,L-n);assert(cap<=21);
        for(int j=0;j<=cap;j++){
            for(int i=0;i<=min(j,L-n-j);i++){
                for(int v=0;v<int(loops[j].size());v++){
                    int limit=i==j?v+1:int(loops[i].size());
                    for(int u=0;u<limit;u++)test(loops[i][u],loops[j][v],c);
                }
            }
        }
    }
    void search(){
        auto lp=parts<false>(),cp=parts<true>();
        Profile empty;
        auto keepa=[&](const Profile& x){loops[x.order].push_back(x);};
        auto keepb=[&](const Profile& x){bridges[x.order].push_back(x);};
        build<false>(empty,lp,0,21,keepa);
        build<true>(empty,cp,0,21,keepb);
        for(int n=0;n<22;n++)if(lo<=n&&n<hi){
            int k=0;
            for(auto &b:loops[n])maxloop(b,k++);
            for(auto &c:bridges[n])maxbridge(c);
            cout<<n<<" cumulative "<<stats.total<<" eligible "<<stats.eligible<<" open "<<stats.open<<endl;
        }
        if(hi>22){
            auto visitloop=[&](const Profile& b){if(b.order>21)maxloop(b,0);};
            auto visitbridge=[&](const Profile& c){if(c.order>21)maxbridge(c);};
            build<false>(empty,lp,0,hi-1,visitloop);
            build<true>(empty,cp,0,hi-1,visitbridge);
        }
        out.close();assert(out);
        cout<<"range "<<lo<<" "<<hi<<" total "<<stats.total<<" eligible "<<stats.eligible<<" open "<<stats.open<<endl;
        u64 count=stats.open;
        for(int i=0;i<K;i++){
            cout<<fields[i].p<<" "<<stats.by[i]<<endl;
            count+=stats.by[i];
        }
        assert(count==stats.eligible);
        if(lo==0&&hi==44)assert(stats.total==7613621786ULL);
        cout<<"FINISHED modular pass, residual lists "<<stats.open<<endl;
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 2;
    for(int i=0,m=101;i<K;m+=2){
        if(fields[i].init(m)){
            if(fields[i].qr[45])par45|=u64(1)<<i;
            i++;
        }
    }
    Run(argc==4?argv[3]:"",stoi(argv[1]),stoi(argv[2])).search();
}
