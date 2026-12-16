#include "local.hpp"
using namespace Local;
int main(int argc,char **argv){
    int host=argc>1?atoi(argv[1]):21;
    int m=argc>2?atoi(argv[2]):19;
    int k=argc>3?atoi(argv[3]):10;
    int mode=argc>4?atoi(argv[4]):0; // 1 extremal bound, 2 triangle count
    int step=argc>5?atoi(argv[5]):1;
    int cores=argc>6?atoi(argv[6]):4;
    int cap=argc>7?atoi(argv[7]):500000;
    auto all=Local::read("../r35.txt",10,k,m);
    Table table(all);
    int ell=host-k-1;
    auto d=Local::read("privates.txt",ell,ell);
    vector<Pattern> pat;for(auto &c:all)if(c.n==k)pat.emplace_back(c);
    cout<<"V "<<host<<" min "<<m<<" maxdeg "<<k<<" C "<<pat.size()<<" D "<<d.size()<<" table "<<table.entries.size()<<" "<<seconds()<<endl;
    mt19937 rng(672);shuffle(d.begin(),d.end(),rng);mutex lock;Stats total;
    atomic<int> at{0};vector<thread> jobs;
    for(int proc=0;proc<cores;proc++)jobs.emplace_back([&]{
        Stats st;Options op;
        for(;;){
            int id=at.fetch_add(step);if(id>=int(d.size()))break;
            auto &q=d[id];bool set=false;
            for(auto &p:pat){
                int lower=9*k-2*p.c.e;
                int upper=(k-1)*k-2*p.c.e;
                int jmin=max(10*ell-2*q.e,lower);
                int jmax=min(k*ell-2*q.e,upper);
                if(mode&1)jmax=min(jmax,(host==20?100:107)-k-p.c.e-q.e);
                if(jmax<jmin)continue;
                if(k==10&&(mode&2)&&3*q.t<3*p.c.requiredTriangles(host))continue;
                if(!set){op.setup(table,q,k);set=true;}
                bool bad=false;for(int i=0;i<k;i++)if(op.row[p.d[i]].empty())bad=true;
                if(bad)continue;
                DFS y(table,p,q,op,m,cap);
                y.st.cases++;y.run(0,jmax-lower);st.add(y.st);
                if(y.st.open){
                    lock_guard<mutex> l(lock);
                    cout<<"OPEN "<<p.c.no<<" "<<q.no<<" rows ";
                    for(int t=0;t<k;t++)cout<<y.row[t]<<" ";cout<<endl;
                    at.store(d.size());break;
                }
            }
        }
        lock_guard<mutex> l(lock);total.add(st);
    });
    for(auto &t:jobs)t.join();
    total.show();cout<<"elapsed "<<seconds()<<endl;
}
