// Full replay for the six-party inventory. Build with the directory
// src/hec/_native of the pinned catalogue on the include path.
// The original Engine serves *only* as a decoder for the closure primitive.
// The checks below do not use the engine's domain, adjacency, pins or verifier.
#define HEC_CLOSURE_LIBRARY
#include "closure.cpp"
#include <cstring>
#ifdef _WIN32
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C"
#endif
namespace audit {
using std::vector;
using word=uint64_t;
struct Layout {
    vector<int> left,right,positive,negative,domain,lookup;
    int L,R;
    // The LHS uses supports in increasing cardinality and lexicographic order.
    Layout(const int *v) {
        vector<int> masks;
        for(int a=1;a<64;a++)masks.push_back(a);
        std::sort(masks.begin(),masks.end(),[](int a,int b){
            int c=__builtin_popcount(a),d=__builtin_popcount(b);
            if(c!=d)return c<d;
            int x=a^b;
            return (a&(x&-x))!=0;
        });
        for(int i=0;i<63;i++){
            int c=v[i];
            need(c>=-255&&c<=255,"bounded normal");
            if(c>0){left.push_back(masks[i]);positive.push_back(c);}
            if(c<0){right.push_back(masks[i]);negative.push_back(-c);}
        }
        L=(int)left.size();R=(int)right.size();
        need(0<L&&L<=25&&R>0&&R<=63,"bad dimensions");
        vector<int> exclude(L),include(L);
        for(int i=0;i<L;i++)for(int j=i+1;j<L;j++){
            if((left[i]&left[j])==0)exclude[i]|=1<<j;
            if((left[i]&left[j])==left[i])include[i]|=1<<j;
        }
        auto list=[&](auto&& self,int i,int a)->void{
            if(i<0){domain.push_back(a);return;}
            self(self,i-1,a);
            if((a&exclude[i])==0 && (a&include[i])==include[i])self(self,i-1,a|(1<<i));
        };
        list(list,L-1,0);
        lookup.assign(1u<<L,-1);
        for(unsigned i=0;i<domain.size();i++)lookup[domain[i]]=i;
    }
    void check(const vector<uint16_t>& y,word*stats){
        int m=(int)domain.size();
        need(m>0&&y.size()==size_t(m)*R,"seed row count");
        for(int i=0;i<m;i++){
            for(int j=0;j<R;j++)need(y[i*R+j]<=negative[j],"capacity");
        }
        for(int p=0;p<=6;p++){
            int x=0;
            for(int i=0;i<L;i++)if((left[i]>>p)&1)x|=1<<i;
            int r=lookup[x];
            need(r>=0,"missing pin");
            for(int j=0;j<R;j++)need(y[r*R+j]==(((right[j]>>p)&1)?negative[j]:0),"pin");
        }
        word edges=0;
        for(int i=0;i<m;i++){
            int x=domain[i];
            for(int bits=x;bits;bits&=bits-1){
                int j=lookup[x^(bits&-bits)];
                if(j<0)continue;
                int d=0;
                for(int k=0;k<R;k++)d+=std::abs(int(y[i*R+k])-int(y[j*R+k]));
                need(d<=positive[__builtin_ctz(bits)],"weighted edge");
                ++edges;
            }
        }
        stats[0]=m;stats[1]=edges;stats[2]=m*R;
    }
};
struct Input {
    int n;
    const int *p;
    int get(){
        need(n>0,"truncated");
        n--;return *p++;
    }
};
void closure_seed(const int*v,const Layout&m,Input& f,vector<uint16_t>& y) {
    const Problem p(6,vector<int32_t>(v,v+63));
    need(p.vertices.size()==m.domain.size(),"closure domain length");
    for(size_t i=0;i<p.vertices.size();i++)need(p.vertices[i]==unsigned(m.domain[i]),"closure domain order");
    int a=f.get(),e=f.get(),pairs=f.get(),high=f.get(),choices=f.get(),num=f.get();
    need(a>=0&&a<=128&&e>=0&&e<=1024&&choices>=0&&choices<=int(y.size()),"closure configuration");
    vector<int> ex(choices,-1);
    for(int i=0;i<num;i++){
        int k=f.get(),u=f.get();
        need(k>=0&&k<choices&&u>=0&&ex[k]<0,"invalid exception");
        ex[k]=u;
    }
    Engine g(p,a,e,pairs,{});
    g.run([&](unsigned step,unsigned width,unsigned,unsigned){
        need(step<ex.size(),"missing choice");
        return ex[step]<0 ? (high?width:0u):unsigned(ex[step]);
    });
    need(g.tape.size()==ex.size(),"unused choice");
    y=g.low;
}
void dag_seed(const Layout&m,Input& f,vector<uint16_t>& y){
    int leaves=f.get(),nodes=f.get();
    need(leaves>0&&nodes>=0&&leaves<=f.n&&nodes<=f.n/3,"dag dimensions");
    vector<int> values(leaves);
    for(int& a:values){a=f.get();need(a>=0&&a<=255,"dag leaf");}
    struct Op {int k,l,r;};
    vector<Op> g(nodes);
    for(int i=0;i<nodes;i++){
        int b=f.get(),l=f.get(),r=f.get();
        need(b>=0&&b<m.L&&l>=0&&l<leaves+i&&r>=0&&r<leaves+i,"dag");
        g[i]={b,l,r};
    }
    for(int j=0;j<m.R;j++){
        int root=f.get();need(root>=0&&root<nodes+leaves,"dag root");
        for(size_t i=0;i<m.domain.size();i++){
            int k=root;
            while(k>=leaves){
                const auto& a=g[k-leaves];
                k=(m.domain[i]>>a.k)&1?a.r:a.l;
            }
            y[i*m.R+j]=uint16_t(values[k]);
        }
    }
}
void cuts(const Layout&m,Input&f,vector<uint16_t>&y){
    int terms=f.get();
    need(terms>0&&terms<=f.n/2,"bad DNF");
    vector<int> positive(terms),negative(terms);
    for(int k=0;k<terms;k++){
        positive[k]=f.get();negative[k]=f.get();
        need(positive[k]>=0&&negative[k]>=0&&(positive[k]&negative[k])==0&&
            ((positive[k]|negative[k])>>m.L)==0,"DNF mask");
    }
    int rows=(int)m.domain.size();
    vector<vector<int>> layers;vector<int> which;
    for(int j=0;j<m.R;j++)for(int z=0;z<m.negative[j];z++){
        int sz=f.get();need(sz>=0&&sz<=terms&&sz<=f.n,"DNF size");
        layers.emplace_back(sz);which.push_back(j);
        for(int& h:layers.back()){h=f.get();need(h>=0&&h<terms,"DNF index");}
    }
    vector<word> bits(m.L),ok(terms);
    for(int i=0;i<rows;i+=64){
        std::fill(bits.begin(),bits.end(),0);
        int k=std::min(rows-i,64);
        for(int a=0;a<k;a++)for(int z=m.domain[i+a];z;z&=z-1)bits[__builtin_ctz(z)]|=word(1)<<a;
        word full=(k==64?~word(0):((word(1)<<k)-1));
        for(int j=0;j<terms;j++){
            word t=full;
            for(int z=positive[j];z;z&=z-1)t&=bits[__builtin_ctz(z)];
            for(int z=negative[j];z;z&=z-1)t&=~bits[__builtin_ctz(z)];
            ok[j]=t;
        }
        for(size_t j=0;j<layers.size();j++){
            word x=0;for(int h:layers[j])x|=ok[h];
            while(x){y[(i+__builtin_ctzll(x))*m.R+which[j]]++;x&=x-1;}
        }
    }
}
void table(const Layout&m,const uint8_t *data,int bytes,vector<uint16_t>&y){
    vector<int> width;
    for(int b:m.negative)width.push_back(32-__builtin_clz(b));
    int p=0,avail=0;unsigned value=0;
    for(size_t i=0;i<y.size();i++){
        int b=width[i%m.R];
        if(avail<b){need(p<bytes,"short table");value|=unsigned(data[p++])<<avail;avail+=8;}
        y[i]=uint16_t(value&((1u<<b)-1));value>>=b;avail-=b;
    }
    need(p==bytes&&value==0,"table trailing data");
}
}
EXPORT int verify_seed(const int *v,int kind,const int *params,int count,
                       const uint8_t* data,int bytes,uint64_t *stats,char *err){
    using namespace audit;
    try{
        Layout m(v);Input f{count,params};
        vector<uint16_t> y(m.domain.size()*m.R,0);
        if(kind==0)closure_seed(v,m,f,y);
        else if(kind==1)cuts(m,f,y);
        else if(kind==2)dag_seed(m,f,y);
        else if(kind==3)table(m,data,bytes,y);
        else throw std::runtime_error("invalid method");
        need(f.n==0,"trailing data");
        m.check(y,stats);
        return 0;
    }catch(const std::exception& e){
        std::strncpy(err,e.what(),255);err[255]=0;
        return -1;
    }
}
