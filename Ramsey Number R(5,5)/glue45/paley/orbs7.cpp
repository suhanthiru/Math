#include "mix7.hpp"
// Quotient the marked 17-side by simultaneous permutations of L.
// All 16-side contact assignments will still be considered.
vector<Tuples> representatives(int word,const Shape& g,const string &stem){
    auto rows=read17("b"+to_string(word)+".rows");
    set<Tuples> kept;
    int root=0;for(int z=1;z<7;z++)if(count1(g.r[z])>=count1(g.r[root]))root=z;
    vector<Labels> maps;
    Labels p=ID;do{
        if(g.word(p)==word)maps.push_back(p);
    }while(next_permutation(p.begin(),p.end()));
    for(auto &r:rows){
        Tuples best;best.fill(~0u);
        for(auto &m:maps){
            Tuples t;t.fill(~0u);
            for(int k=0;k<136;k++){
                Tuples q;
                for(int j=0;j<7;j++)q[j]=P.rows[P.orbit[P.id[r[m[j]]]][k]];
                if(tie(q[root],q)<tie(t[root],t))t=q;
            }
            best=min(best,t);
        }
        kept.insert(best);
    }
    ofstream f(stem+".rows");assert(f);for(auto &q:kept){for(auto x:q)f<<x<<" ";f<<"\n";}
    f.close();assert(f);
    cout<<"orbits "<<word<<" original "<<rows.size()<<" group "<<maps.size()<<" kept "<<kept.size()<<endl;
    return vector<Tuples>(kept.begin(),kept.end());
}
int main(int argc,char **argv){
    if(argc<5)return 2;
    P.init();auto ps=sixteen();int cpus=atoi(argv[1]);u64 cap=stoull(argv[2]);int stop=atoi(argv[3]);
    for(int w=4;w<argc;w++){
        int word=atoi(argv[w]);Shape g(7,word);string stem="r"+to_string(word);
        auto rows=representatives(word,g,stem);
        if(!cpus)continue;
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
