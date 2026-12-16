#include "cones.hpp"
#include <mutex>
#include <string>
// Classify remaining possibilities AFTER the proof. The filters here only
// record data, never replace a required inequality.
static int bits3[35];
struct Special{
    U r,e;
    int mode,detail;
};
struct Proof {
    Tree tree;Tensor data;
    U tight_no_core=0,tree_possible=0;
    U processed=0,sample=1;
    vector<Special> specials;
    // Necessary for optimality on any proper support by six-colour theorem.
    int cores[35],ncores;
    int good[35];
    int fill_cores(const Rows&r,U e){
        int covered=0;ncores=0;
        for(U b=e;b;b&=b-1){
            int id=bitno(b);
            auto [i,j,k]=faces[id];
            if(!((arc(r,i,j)&&arc(r,j,k)&&arc(r,k,i))||(arc(r,i,k)&&arc(r,k,j)&&arc(r,j,i))))continue;
            int s=bits3[id];
            covered|=s;
            cores[ncores]=s;
            int valid=0;
            for(int a=0;a<7;a++){
                int d=0;
                for(int u=s;u;u&=u-1) for(int v=s;v;v&=v-1) d+=data.a[a][bitno(u)][bitno(v)];
                if(d==5)valid|=1<<a;
            }
            good[ncores++]=valid;
        }
        return covered;
    }
    bool stationary_cover(int set)const{
        int hit=0;
        for(int h=0;h<ncores;h++)
            if(!(cores[h]&~set)&&!(set&~good[h]))hit|=cores[h];
        return hit==set;
    }
    void process(const Rows&r,U e){
        if(sample!=1 && (processed++)%sample)return;
        data.fill(r,e);
        int color[7];bool tight=false;
        int id=data.anchor(r,e,color,tight);
        auto&stats=tree.stats;
        if(id>=0){
            ++stats.anchors;
            if(!tight)return;
            ++stats.tight;
            if(fill_cores(r,e)!=127){++tight_no_core;return;}
            int drops=0,t=bits3[id];
            for(int s=t;s;s=(s-1)&t)if(stationary_cover(127^s))drops++;
            if(drops) specials.push_back({directed(r),e,1,id});
            return;
        }
        ++stats.trees;
        if(!tree.prove(data)){
            ++stats.bad;
            specials.push_back({directed(r),e,-1,tree.steps});return;
        }
        if(!tree.flat)return;
        if(fill_cores(r,e)!=127)return;
        int pairs=0;
        for(int f=tree.flat;f;f&=f-1){
            int t=bitno(f);
            int i=tree.p[t],j=tree.q[t];
            if(stationary_cover(127^(1<<i))&&stationary_cover(127^(1<<j)))pairs|=1<<t;
        }
        if(pairs){
            specials.push_back({directed(r),e,2,pairs});
            ++tree_possible;
        }
    }
};
int main(int argc,char**argv) {
    setup();
    for(int t=0;t<35;t++){
        auto [i,j,k]=faces[t];
        bits3[t]=(1<<i)|(1<<j)|(1<<k);
    }
    auto start=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Orientations alg;
    cerr<<"base orbits "<<alg.bases.size()<<" time "<<elapsed()<<endl;
    int threads=argc>1?atoi(argv[1]):5;
    int rate=argc>2?atoi(argv[2]):1000;
    const string file=argc>3?argv[3]:"sample";
    int begin=argc>4?atoi(argv[4]):0, end=argc>5?atoi(argv[5]):alg.bases.size();
    if(threads<1 || threads>32 || rate<1||begin<0||end<=begin||end>int(alg.bases.size()))return 2;
    atomic<int> index{begin};
    vector<Count>counts(alg.bases.size());
    vector<Stats>stats(alg.bases.size());
    vector<thread> workers;mutex io;
    ofstream detail(file+".tsv"),witnesses(file+".special");
    if(!detail||!witnesses)throw runtime_error("log");
    int progress=0;
    for(int tid=0;tid<threads;tid++)workers.emplace_back([&,tid]{
        Proof work;work.sample=rate;
        for(;;){
            int i=index++;
            if(i>=end)break;
            work.tree.stats={};work.specials.clear();work.tree_possible=work.tight_no_core=0;
            counts[i]=run_base(alg,i,work);
            stats[i]=work.tree.stats;
            lock_guard<mutex> lock(io);
            detail<<i<<' '<<alg.bases[i].code<<' ';
            counts[i].write(detail)<<' ';stats[i].write(detail);
            detail<<" potential "<<work.specials.size()<<" tree_possible "<<work.tree_possible<<'\n';
            for(auto&w:work.specials)witnesses<<i<<" "<<w.r<<" "<<w.e<<" "<<w.mode<<" "<<w.detail<<"\n";
            if(++progress%200==0){
                detail.flush();witnesses.flush();
                cerr<<progress<<" bases done, time "<<elapsed()<<endl;
            }
        }
    });
    for(auto& w:workers)w.join();
    Count c;Stats st;
    for(int i=begin;i<end;i++){
        c.merge(counts[i]);st.merge(stats[i]);
    }
    detail.flush();witnesses.flush();
    if(!detail||!witnesses) throw runtime_error("io fail");
    c.write(cout)<<endl;st.write(cout)<<endl;
    if(begin==0&&end==(int)alg.bases.size()){
        assert(c.orientations==2142288 && c.omass==10460353203ULL);
        assert(c.records==81768143 && c.labelled==398344168371ULL);
    }
    if(rate==1) {
        assert(c.records==st.trees+st.anchors);
        if(!st.bad)assert(st.nodes+st.trees==2*(st.curv+st.degree+st.mixed));
    }
    cout<<"range "<<begin<<" "<<end<<" sample every "<<rate<<" elapsed "<<elapsed()<<endl;
    if(st.bad || rate!=1)return 1;
}
