#include "dfs.hpp"
int main(int argc,char**argv){
    int e=argc>1?atoi(argv[1]):15;
    int n=argc>2?atoi(argv[2]):10;
    int cap=argc>3?atoi(argv[3]):10000;
    int threads=argc>4?atoi(argv[4]):4;
    int selector=argc>5?atoi(argv[5]):0;
    auto c=patterns();auto d=readD();vector<pair<int,int>> pairs;
    mt19937 rng(42);
    for(auto &b:d)if(b.e==e+10){
        Gram g(b);
        if(g.allgap()<0)continue;
        for(auto &a:c)if(a.C.e==e&&(!selector||a.C.md==selector)){
            pairs.emplace_back(b.number,int(&a-c.data()));
        }
    }
    shuffle(pairs.begin(),pairs.end(),rng);atomic<int> at{0},claimed{0};
    vector<thread> work;mutex lock;Metrics all;
    cout<<"before windows "<<pairs.size()<<endl;
    for(int j=0;j<threads;j++)work.emplace_back([&]{
        Options o;
        for(;;){
            int q=at.fetch_add(1);if(q>=int(pairs.size())||claimed.load()>=n)break;
            auto [b,a]=pairs[q];
            if(!o.setup(d[b])||!o.has(c[a].C))continue;
            if(claimed.fetch_add(1)>=n)break;
            DFS dfs(d[b],c[a],o,cap,0);dfs.m.pairs=1;
            double start=seconds();dfs.run();
            lock_guard<mutex> guard(lock);
            all+=dfs.m;
            if(n<=100)cout<<b<<" "<<c[a].C.number<<" "<<c[a].C.degrees()<<" "<<dfs.m.visits<<" "<<dfs.m.wtests[4]<<" "<<dfs.m.ready<<" "<<dfs.m.admitted<<" "<<seconds()-start<<endl;
        }
    });
    for(auto&t:work)t.join();
    cout<<all<<seconds()<<endl;
}
