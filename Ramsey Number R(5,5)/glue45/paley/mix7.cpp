#include "mix7.hpp"
int main(int argc,char **argv){
    if(argc<5)return 2;
    auto ps=sixteen();int cpus=atoi(argv[1]);u64 cap=stoull(argv[2]);int stop=atoi(argv[3]);
    for(int w=4;w<argc;w++){
        int word=atoi(argv[w]);Shape g(7,word);string stem="b"+to_string(word);
        auto rows=read17(stem+".rows");
        cout<<"code "<<word<<" first "<<rows.size()<<" sec "<<seconds()<<endl;
        for(int k=0;k<2;k++){
            Lists t(ps[k]);string prefix=stem+"_a"+to_string(k);
            mutex mu;atomic<int> at{0};vector<thread> pool;
            int n=int(rows.size());if(stop)n=min(n,stop);
            vector<vector<Tuples>> out(n);
            for(int d=0;d<cpus;d++)pool.emplace_back([&]{
                for(;;){
                    int i=at.fetch_add(1);if(i>=n)break;
                    Walk16 walk(t,g,rows.at(i),cap);walk.start();
                    out[i].swap(walk.output);
                    lock_guard<mutex> guard(mu);
                    cout<<word<<" side "<<k<<" b "<<i<<" results "<<walk.num<<" nodes "<<walk.calls<<" cut "<<(cap&&walk.num>=cap)<<" sec "<<seconds()<<endl;
                }
            });
            for(auto &worker:pool)worker.join();
            u64 total=0;
            ofstream f(prefix+".pairs");assert(f);
            for(int i=0;i<n;i++){
                total+=out[i].size();
                for(auto &s:out[i]){f<<i;for(auto a:s)f<<" "<<a;f<<"\n";}
            }
            f.close();assert(f);
            cout<<"total "<<word<<" side "<<k<<" rows "<<total<<" sec "<<seconds()<<endl;
        }
    }
}
