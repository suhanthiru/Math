// Independent integer replay via every one of the 7! slot orderings.
// C++20 with signed __int128. Compile with -ftrapv and without -DNDEBUG.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using U=uint64_t;
using I=__int128;
using W=int64_t;
static_assert(endian::native==endian::little);
static int id[7][7][7],len[8],pid[7][7];
static array<int,3> tr[35];
static vector<U> forbid;
struct Adjacent {
    U x=0,y=0;
    U apply(U h) const{
#if defined(__BMI2__)
        U q=_pext_u64(h,x)^_pext_u64(h,y);
        return h^_pdep_u64(q,x)^_pdep_u64(q,y);
#else
        U xx=x,yy=y,s=h;
        while(xx){
            int i=countr_zero(xx),j=countr_zero(yy);
            if(((h>>i)^(h>>j))&1)s^=(U(1)<<i)|(U(1)<<j);
            xx&=xx-1;yy&=yy-1;
        }
        return s;
#endif
    }
};
static array<Adjacent,6> swaps;
static array<Adjacent,5040> cycle;
static inline int bit(U h,int i){return (h>>i)&1;}
static U relabel(U h,const vector<int>&f){
    U r=0;
    for(int b=0;b<len[f.size()];b++){
        auto [i,j,k]=tr[b];
        r|=((h>>id[f[i]][f[j]][f[k]])&1)<<b;
    }
    return r;
}
static int orbit(int k,U h){
    set<U> v;
    vector<int> p(k);
    iota(p.begin(),p.end(),0);
    do v.insert(relabel(h,p));while(next_permutation(p.begin(),p.end()));
    return int(v.size());
}
static void prepare(){
    int count=0,pc=0;
    for(int k=0;k<7;k++){
        for(int i=0;i<k;i++)pid[i][k]=pid[k][i]=pc++;
        for(int j=0;j<k;j++)for(int i=0;i<j;i++){
            tr[count]={i,j,k};
            auto t=tr[count];
            do id[t[0]][t[1]][t[2]]=count;while(next_permutation(t.begin(),t.end()));
            count++;
        }
        len[k+1]=count;
    }
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++){
        forbid.push_back((U(1)<<id[i][j][k])|(U(1)<<id[i][j][l])|(U(1)<<id[i][k][l])|(U(1)<<id[j][k][l]));
    }
    for(int i=0;i<6;i++)for(int b=0;b<35;b++){
        auto r=tr[b];
        bool a=find(r.begin(),r.end(),i)!=r.end(),c=find(r.begin(),r.end(),i+1)!=r.end();
        if(a&&!c)swaps[i].x|=U(1)<<b;
        if(!a&&c)swaps[i].y|=U(1)<<b;
    }
    // Insert the new largest label at each position, alternating direction.
    vector<vector<int>> perms(1);
    for(int k=0;k<7;k++){
        vector<vector<int>> next;
        bool reverse=false;
        for(const auto&p:perms){
            for(int j=0;j<=k;j++){
                auto q=p;
                q.insert(q.begin()+(reverse?j:k-j),k);
                next.push_back(q);
            }
            reverse=!reverse;
        }
        perms.swap(next);
    }
    set<vector<int>> unique(perms.begin(),perms.end());
    assert(unique.size()==5040 && perms.size()==5040);
    for(int b=0;b<5040;b++){
        auto p=perms[b],q=perms[(b+1)%5040];
        int i=0;while(i<7&&p[i]==q[i])i++;
        assert(i<6);
        swap(p[i],p[i+1]);assert(p==q);
        cycle[b]=swaps[i];
    }
    // Verify on a basis: adjacent swaps act exactly on all 35 bits.
    for(int i=0;i<6;i++)for(int b=0;b<35;b++){
        vector<int> f={0,1,2,3,4,5,6};swap(f[i],f[i+1]);
        assert(swaps[i].apply(U(1)<<b)==relabel(U(1)<<b,f));
    }
}
static bool free_mask(U h){
    for(U f:forbid)if((h&f)==f)return false;
    return true;
}
// For a possible link graph of vertex six, count its set of triangles.
// Then a subset zeta transform counts the link graphs allowed by each H6.
static U census(){
    vector<U> ways(1<<20);
    for(unsigned g=0;g<(1u<<15);g++){
        unsigned t=0;
        for(int b=0;b<20;b++){
            auto [i,j,k]=tr[b];
            if(bit(g,pid[i][j])&&bit(g,pid[i][k])&&bit(g,pid[j][k]))t|=1u<<b;
        }
        ways[t]++;
    }
    for(int i=0;i<20;i++)for(int k=0;k<1<<20;k++)
        if(bit(k,i))ways[k]+=ways[k^(1<<i)];
    U s=0;
    for(int h=0;h<(1<<20);h++)if(free_mask(h))s+=ways[((1<<20)-1)^h];
    return s;
}
template<class T>T read1(istream&in){
    T v{};
    in.read(reinterpret_cast<char*>(&v),sizeof(T));assert(in);return v;
}
struct Ref{int offset=0,col=0;};
struct Gram{
    vector<Ref> flags;
    vector<I> value;
    explicit Gram(int m):flags(1<<len[m]),value(1){}
    void block(istream&base,istream&packet,int k,int root,int n,int d,int width){
        vector<int>labels(n);
        int m=(k+7)/2,sz=int(value.size());
        vector<int>f(m);iota(f.begin(),f.end(),0);
        for(int i=0;i<n;i++){
            int z=read1<int>(base);labels[i]=z;
            assert(z>=0 && z<int(flags.size()) && z%(1<<len[k])==root);
            do{
                Ref& a=flags[relabel(z,f)];
                assert(!a.offset||a.col==i);
                a={sz+i*n,i};
            }while(next_permutation(f.begin()+k,f.end()));
        }
        int mult=orbit(k,root);
        vector<I> V(n*d);
        for(I& x:V){
            I old=read1<int>(base);
            I diff=width==8?read1<W>(packet):read1<int>(packet);
            x=old*1000+diff;
        }
        value.resize(sz+n*n);
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            I a=0;
            for(int l=0;l<d;l++)a+=V[i*d+l]*V[j*d+l];
            value[sz+i*n+j]=value[sz+j*n+i]=a*mult;
        }
    }
    inline I eval(int x,int y) const{
        // When a labelled type fails to match, both slots score zero.
        Ref a=flags[x],b=flags[y];
        assert(bool(a.offset)==bool(b.offset));
        return value[a.offset+b.col];
    }
};
struct Mat{
    int n;
    vector<I>q;
    explicit Mat(int n):n(n),q(n*n){}
    I operator()(int i,int j)const{return q[i*n+j];}
    void add(istream&packet,int k,int root){
        vector<I> z(n);
        for(I& a:z)a=read1<W>(packet);
        I l=read1<W>(packet);assert(l>=0);l*=orbit(k,root);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)q[i*n+j]+=l*z[i]*z[j];
    }
};
struct Six{
    I Y=0;
    array<I,15> Z{};
    void add(const Mat&M){
        for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            Y+=M(i,j);
            if(i!=j)Z[pid[i][j]]+=M(i,j);
        }
    }
};
struct Pair{I z=0,y=0;};
struct MixedFour{
    I core[64]{},part[64][16]{},yy[64][64]{},q[64][64]{};
    void init(const Mat& M){
        for(int j=0;j<64;j++){
            for(int v=0;v<4;v++)for(int u=0;u<v;u++)
                if(bit(j,pid[u][v]))core[j]+=M(u,v)+M(v,u);
            for(int s=0;s<16;s++)for(int i=0;i<4;i++)if(bit(s,i))
                part[j][s]+=M(4+j,i);
            for(int r=0;r<64;r++){
                q[j][r]=M(4+j,4+r);
                for(int i:{0,1,2,3,4+j})for(int l:{0,1,2,3,4+r})yy[j][r]+=M(i,l);
            }
        }
    }
    inline Pair eval(int x,int y,int hi)const{
        return {core[hi&63]+part[x][(hi>>6)&15]+part[y][(hi>>10)&15]+(bit(hi,14)?q[x][y]:0),yy[x][y]};
    }
};
struct Checker{
    Gram g1{4},g3{5},g5{6};
    W weights[1024]{};
    vector<int> index6=vector<int>(1<<20,-1);
    vector<Six> six;
    MixedFour four[4];
    Pair two[16][16][64]{};
    explicit Checker(string f,string p){
        ifstream base(f,ios::binary),packet(p,ios::binary);
        assert(base&&packet);
        int width=read1<int>(packet);assert(width==4||width==8);
        for(int i=0;i<1024;i++){
            W w=read1<W>(base);
            weights[i]=w+read1<W>(packet);
            for(int j=1;j<5;j++)read1<W>(base);
        }
        for(int l=0;l<26;l++){
            int k=read1<int>(base),s=read1<int>(base),n=read1<int>(base),d=read1<int>(base);
            assert(k==1||k==3||k==5);
            (k==1?g1:k==3?g3:g5).block(base,packet,k,s,n,d,width);
        }
        assert(base.peek()==EOF);
        for(int k:{6,4,2}){
            int n=read1<int>(packet);
            assert(n>=0);
            vector<Mat> r(4,Mat(k==4?68:18));
            for(int i=0;i<n;i++){
                int j=read1<int>(packet);
                if(k==6){
                    assert(0<=j&&j<(1<<20));
                    Mat h(6);h.add(packet,6,j);
                    if(index6[j]<0){index6[j]=int(six.size());six.emplace_back();}
                    six[index6[j]].add(h);
                }else{
                    assert(0<=j&&j<=(k==4?3:0));r[j].add(packet,k,(1<<j)-1);
                }
            }
            if(k==4)for(int j=0;j<4;j++)four[j].init(r[j]);
            if(k==2){
                const Mat&M=r[0];
                for(int x=0;x<16;x++)for(int y=0;y<16;y++)for(int e=0;e<64;e++){
                    Pair& b=two[x][y][e];
                    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
                        I m=M(i==2?2+x:i,j==2?2+y:j);
                        b.y+=m;
                        int u=i,v=j==2?3:j;
                        if(u!=v && bit(e,pid[u][v]))b.z+=m;
                    }
                }
            }
        }
        assert(packet.peek()==EOF);
    }
    // Return the three Gram terms, two degree terms, and (Z,Y) by root size.
    struct Result{
        U key=0,aut=0;
        I t[11]{};
    };
    static inline int pick(U h,U mask){
#if defined(__BMI2__)
        return int(_pext_u64(h,mask));
#else
        int x=0,b=1;
        while(mask){if(h&(mask&-mask))x|=b;mask&=mask-1;b*=2;}
        return x;
#endif
    }
    Result eval(U host)const{
        Result r;r.key=host;
        I* v=r.t;
        U h=host;
        for(const auto&sw:cycle){
            r.key=min(r.key,h);r.aut+=h==host;
            int f6=h&0xfffff, f5=f6&1023,f4=f5&15;
            int e=h>>20;
            v[0]+=g1.eval(f4,pick(h,(1ULL<<16)|(1ULL<<26)|(1ULL<<30)|(1ULL<<34)));
            v[1]+=g3.eval(f5,pick(h,1ULL|(7ULL<<10)|(7ULL<<20)|(7ULL<<30)));
            v[2]+=g5.eval(f6,f5|((e&1023)<<10));
            I w=weights[f5];
            if(bit(e,10))v[3]+=w;
            v[4]+=w;
            int l=index6[f6];
            if(l>=0){
                auto&a=six[l];
                for(unsigned t=e;t;t&=t-1)v[5]+=a.Z[countr_zero(t)];
                v[6]+=a.Y;
            }
            if((f4&(f4+1))==0&&f4<8){
                Pair s=four[popcount(unsigned(f4))].eval(f5>>4,(h>>10)&63,e);
                v[7]+=s.z;v[8]+=s.y;
            }
            int y=pick(h,(1ULL<<4)|(1ULL<<10)|(3ULL<<16));
            const Pair& s=two[f4][y][(e&7)|((e>>3)&56)];
            v[9]+=s.z;v[10]+=s.y;
            h=sw.apply(h);
        }
        assert(h==host);
        for(int i=0;i<3;i++)v[i]*=5;
        for(int i=3;i<5;i++){assert(v[i]%48==0);v[i]/=48;}
        return r;
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    prepare();
    int n=atoi(argv[5]),rate=atoi(argv[6]);
    assert(n>=1&&n<=32&&rate>=1);
    auto begin=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
    U total=census();cout<<"zeta-transform labelled count "<<total<<endl;
    static Checker check(argv[1],argv[3]);
    ifstream f(argv[2]);assert(f);
    vector<U> hosts,aut;
    string line;unsigned number=0;
    while(getline(f,line)){
        if(number++%rate)continue;
        U h=stoull(line);
        assert((h>>35)==0 && free_mask(h));
        hosts.push_back(h);
        aut.push_back(stoull(line.substr(line.find_last_of(' ')+1)));
    }
    assert(number==1295600);
    vector<Checker::Result> results(hosts.size());
    cout<<"hosts "<<hosts.size()<<" threads "<<n<<" rate "<<rate<<" start "<<elapsed()<<endl;
    atomic<size_t> count{0};
    vector<thread> workers;
    for(int idt=0;idt<n;idt++)workers.emplace_back([&]{
        for(;;){
            size_t j=count.fetch_add(128);if(j>=hosts.size())return;
            if(j%131072==0)cout<<"host "<<j<<" time "<<elapsed()<<endl;
            for(size_t i=j;i<min(j+128,hosts.size());i++)results[i]=check.eval(hosts[i]);
        }
    });
    for(auto& w:workers)w.join();
    ofstream out(argv[4],ios::binary);assert(out);
    vector<U> keys;
    U size=0;
    for(size_t i=0;i<hosts.size();i++){
        const auto&r=results[i];keys.push_back(r.key);
        assert(r.aut==aut[i]&&r.aut>0&&5040%r.aut==0);
        size+=5040/r.aut;
        out.write(reinterpret_cast<const char*>(&hosts[i]),8);
        out.write(reinterpret_cast<const char*>(r.t),sizeof r.t);
    }
    out.flush();assert(out);
    sort(keys.begin(),keys.end());
    assert(adjacent_find(keys.begin(),keys.end())==keys.end());
    if(rate==1)assert(size==total);
    cout<<"distinct "<<keys.size()<<" labelled "<<size<<" elapsed "<<elapsed()<<endl;
}
