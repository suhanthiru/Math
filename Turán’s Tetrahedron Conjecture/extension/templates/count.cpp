#include "enumerate.hpp"
struct Counter{
    U freq[36]={},cyc[36]={};
    U old=~U(0);int cover[35];U cycle;
    U* local=nullptr;
    void process(const Rows&r,U e){
        ++freq[pop(e)];
        if(old!=directed(r)){
            cycle=0;old=directed(r);
            for(int k=0;k<35;k++){
                auto [a,b,c]=faces[k];
                if((arc(r,a,b)&&arc(r,b,c)&&arc(r,c,a))||(arc(r,a,c)&&arc(r,c,b)&&arc(r,b,a))){
                    cover[k]=(1<<a)|(1<<b)|(1<<c);
                    cycle|=1ULL<<k;
                }
            }
        }
        int hit=0;
        for(U v=cycle&e;v;v&=v-1)hit|=cover[bitno(v)];
        if(hit==127)++cyc[pop(cycle&e)];
    }
};
int main(int argc,char**argv) {
    setup();
    auto start=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Orientations alg;
    cerr<<"base orbits "<<alg.bases.size()<<" time "<<elapsed()<<endl;
    int threads=argc>1?atoi(argv[1]):5;
    atomic<int> index{0};vector<Count>counts(alg.bases.size());
    vector<Counter> work(threads);
    vector<thread> workers;
    for(int tid=0;tid<threads;tid++)workers.emplace_back([&,tid]{
        for(;;){
            int i=index++;
            if(i>=int(alg.bases.size()))break;
            counts[i]=run_base(alg,i,work[tid]);
            if(i%2000==0)cerr<<i<<" time "<<elapsed()<<endl;
        }
    });
    for(auto& w:workers)w.join();
    Count c;
    ofstream f("counts.tsv");
    for(int i=0;i<(int)counts.size();i++){
        c.merge(counts[i]);
        f<<i<<"\t"<<alg.bases[i].code<<"\t"<<counts[i].orientations<<"\t"<<counts[i].omass<<"\t"<<counts[i].records<<"\t"<<counts[i].labelled<<"\n";
    }
    c.write(cout)<<endl;
    assert(c.omass==10460353203ULL);
    U total=0;
    for(int i=0;i<36;i++){
        U a=0,b=0;
        for(auto &w:work){a+=w.freq[i];b+=w.cyc[i];}
        total+=b;
        if(a||b)cout<<i<<" rainbow-freq "<<a<<" covered_by_cycles_of_count "<<b<<endl;
    }
    cout<<"all covered "<<total<<" elapsed "<<elapsed()<<endl;
}
