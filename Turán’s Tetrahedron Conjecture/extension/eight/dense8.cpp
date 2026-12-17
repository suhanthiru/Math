// Deterministic sharded cone check. Inputs are catalogue.cpp records.
// Verify proof tokens with densecheck.cpp. No floating point closing rules.
#include "dense8.hpp"
#include <bit>
#include <string>
#include <cstdio>
static U isolated(const Rows&r){
    U out=0;
    for(int id=0;id<56;id++){
        auto [i,j,k]=faces[id];
        if(bool(dir(r,i,j))+bool(dir(r,j,k))+bool(dir(r,k,i))<2)out|=1ULL<<id;
    }
    return out;
}
static U top(const Rows&r){
    U a=0;
    for(int id=0;id<56;id++){
        auto [i,j,k]=faces[id];
        if((arc(r,i,j)&&arc(r,i,k))||(arc(r,j,i)&&arc(r,j,k))||
           (arc(r,k,i)&&arc(r,k,j)))continue;
        a|=1ULL<<id;
    }
    return a;
}
static U number(const Rows&r){
    U u=directed(r);assert(pop(u)>=21&&pop(u)<=28);
    for(int i=0;i<m;i++){
        assert(!arc(r,i,i));
        for(int j=0;j<i;j++)assert(dir(r,i,j)<3);
    }
    return u;
}
struct Work {
    Tree tree;
    Tensor data;
    U iso,graph=0,idx=0,count=0,bad=0,group=0,expand=0,skip=0;
    ofstream *failed;
    ostream *trace=nullptr;
    void emit(U e){
        if(!trace)return;
        trace->write(reinterpret_cast<const char*>(&e),8);
        uint32_t n=uint32_t(tree.proof.size());
        trace->write(reinterpret_cast<const char*>(&n),4);
        trace->write(reinterpret_cast<const char*>(tree.proof.data()),n);
    }
    bool prove(const Rows&r,U e){
        tree.proof.clear();
        if(!(e&iso)){skip++;tree.proof.push_back(64);return true;}
        data.fill(r,e);
        int color[m];bool tight=false;
        int id=data.anchor(r,e,color,tight);
        if(id>=0) {
            tree.stats.anchors++;
            tree.proof.push_back(65);
            tree.proof.push_back(id);
            for(int h:color)tree.proof.push_back(h);
            return true;
        }
        tree.stats.trees++;
        return tree.prove(data);
    }
    void process(const Rows&r,U e){
        count++;
        if(!prove(r,e)){
            bad++;
            *failed<<idx<<' '<<graph<<' '<<e<<' '<<tree.steps<<'\n';
            tree.proof.clear();
        }
        emit(e);
    }
    void run(U i,U r){
        Rows a{};
        for(int j=0;j<8;j++)a[j]=(r>>(8*j))&255;
        idx=i;graph=number(a);assert(graph==r);iso=isolated(a);
        U e=top(a);
        if(trace)trace->write(reinterpret_cast<const char*>(&graph),8);
        if(prove(a,e)){
            ++group;
            emit(e);
        }else{
            ++expand;
            Enumeration<Work> en{*this};
            U before=count;
            U accepted=en.run(a);
            assert(count-before==accepted);
        }
        if(trace){
            U end=~U(0);
            trace->write(reinterpret_cast<const char*>(&end),8);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=6&&argc!=7)return 2;
    static_assert(endian::native==endian::little);
    // catalogue, shard (0 indexed), number of shards, max cases (0 = all), prefix, [trace filename or - for stdout]
    setup();
    ifstream in(argv[1],ios::binary|ios::ate);assert(in);
    U len=in.tellg();assert(len&&len%12==0);
    U shard=stoull(argv[2]),mod=stoull(argv[3]),limit=stoull(argv[4]);
    if(mod==0||shard>=mod||mod>len/12)return 2;
    string base=argv[5];
    ofstream out(base+".summary"),bad(base+".open"),proof;
    assert(out&&bad);
    Work solve;solve.failed=&bad;
    if(argc==7) {
        if(string(argv[6])=="-")solve.trace=&cout;
        else{proof.open(argv[6],ios::binary);assert(proof);solve.trace=&proof;}
    }
    // Read in large blocks, avoiding random seeks on shared storage.
    U records=0,mass=0;
    vector<char> buffer(12*65536);
    in.seekg(0);
    auto start=chrono::steady_clock::now();
    for(U pos=0;pos<len/12;pos+=65536) {
        U take=min(U(65536),len/12-pos);
        in.read(buffer.data(),take*12);assert(in);
        for(U j=(shard+mod-pos%mod)%mod;j<take;j+=mod) {
            U r;uint32_t orbit;
            memcpy(&r,buffer.data()+12*j,8);
            memcpy(&orbit,buffer.data()+12*j+8,4);
            assert(orbit&&40320%orbit==0);
            solve.run(pos+j,r);
            records++;mass+=orbit;
            if(records%50000==0){
                double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();
                cerr<<"after "<<records<<" opened "<<solve.expand<<" deferred "<<solve.bad<<" nodes "<<solve.tree.stats.nodes<<" seconds "<<seconds<<endl;
            }
            if(limit&&records==limit)break;
        }
        if(limit&&records==limit)break;
    }
    assert(records==min((len/12-1-shard)/mod+1,limit?limit:len));
    if(solve.trace){solve.trace->flush();assert(*solve.trace);}
    if(proof.is_open()){proof.close();assert(proof);}
    bad.close();assert(bad);
    out<<"shard "<<shard<<" modulus "<<mod<<" limit "<<limit<<" total "<<len/12
       <<" records "<<records<<" mass "<<mass<<" grouped "<<solve.group
       <<" expanded "<<solve.expand<<" maximal "<<solve.count<<" deferred "<<solve.bad
       <<" oriented "<<solve.skip<<'\n';
    solve.tree.stats.write(out)<<endl;
    out.close();assert(out);
    cerr<<"processed "<<records<<" deferred "<<solve.bad<<" seconds "
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    return 0; // any .open records require a fresh proof
}
