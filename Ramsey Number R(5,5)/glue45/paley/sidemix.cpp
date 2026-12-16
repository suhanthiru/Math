#include "mix7.hpp"
#include "../tree.hpp"

struct Job7{
    int aType;
    int b;
    Tuples a;
};
struct Proofs7{
    vector<Graph16> a;
    const Shape &g;
    vector<Tuples> b;
    int limit;
    map<Side,int> index;
    vector<Side> list;
    unordered_map<u64,int> cache;
    u64 examined=0,opens=0,trees=0,nodes=0,sat=0,cuts=0;
    Proofs7(Shape &h,string path,int cap):a(sixteen()),g(h),b(read17(path)),limit(cap){}
    int side(const Tuples &s,int id,int z){
        const bool big=id<0;int n=big?17:16;
        Link l{};
        for(int i=0;i<n;i++)l.red[i]=big?P.r[i]:a[id].red[i];
        for(int j=0;j<7;j++){
            u32 x=u32(low(n))^s[j];
            l.red[j+n]=(g.r[j]<<n)|x;
            for(;x;)l.red[take(x)]|=1u<<(n+j);
        }
        vector<u32> cells;Side out;out.m=count1(g.r[z]);out.n=out.m+n-count1(s[z]);
        out.rows.fill(~0u);
        for(u32 x=g.r[z];x;)cells.push_back(1u<<(n+take(x)));
        cells.push_back(u32(low(n))^s[z]);
        out.canon(l,cells);
        auto [it,created]=index.try_emplace(out,int(list.size()));
        if(created)list.push_back(out);
        return it->second;
    }
    bool cover(const Job7 &j,ostream &proof){
        auto&r=b[j.b];auto&t=j.a;
        array<int,7> order;
        for(int z=0;z<7;z++){
            int d=count1(g.r[z]);
            int n=d+33-count1(r[z])-count1(t[z]);
            assert(n<=24);
            int score=5*d+n+5*(n>=22)+7*(n>=23)+4*(n>=24);
            order[z]=z-8*score;
        }
        sort(order.begin(),order.end());
        for(int o:order){
            int z=o&7;
            int d=count1(g.r[z]);int n=d+33-count1(r[z])-count1(t[z]);
            if(d<2||n<20)continue;
            int x=side(t,j.aType,z),y=side(r,-1,z);if(x>y)swap(x,y);
            auto [it,added]=cache.try_emplace((u64(x)<<32)|y,-1);
            if(added){
                Board m(list[x],list[y]);
                auto f=formula(m);
                Search solver(m.x*m.y,f,limit);
                int result=solver.run();it->second=result;
                if(!result){
                    proof<<m<<" "<<solver.proof()<<"\n";
                    trees++;nodes+=solver.visited;
                }else if(result==1)sat++;else cuts++;
            }
            if(it->second==0)return true;
        }
        return false;
    }
};
int main(int argc,char **argv){
    if(argc<4)return 2;
    int word=atoi(argv[1]),limit=atoi(argv[2]),cpus=atoi(argv[3]);
    int maxjobs=argc>4?atoi(argv[4]):0;
    string prefix=argc>5?argv[5]:"dual"+to_string(word);
    string stem=(argc>6?string(argv[6]):"b")+to_string(word);
    auto g=Shape(7,word);P.init();
    vector<Job7> work;
    for(int k=0;k<2;k++){
        ifstream file(stem+"_a"+to_string(k)+".pairs");assert(file);
        Job7 job{};job.aType=k;
        while(file>>job.b){
            for(auto &f:job.a)file>>f;
            assert(file);
            if(maxjobs&&work.size()>=maxjobs)break;
            work.push_back(job);
        }
    }
    cout<<"jobs "<<work.size()<<" threads "<<cpus<<" sec "<<seconds()<<endl;
    vector<thread> pool;mutex io;
    for(int h=0;h<cpus;h++)pool.emplace_back([&,h]{
        Proofs7 prep(g,stem+".rows",limit);
        string part=prefix+"_"+to_string(h);
        ofstream out(part+".trees"),todo(part+".open");
        assert(out&&todo);
        int low=int(work.size()*h/cpus),high=int(work.size()*(h+1)/cpus);
        for(int j=low;j<high;j++){
            auto &v=work[j];prep.examined++;
            if(!prep.cover(v,out)){
                todo<<v.aType;for(auto &x:v.a)todo<<" "<<x;
                for(auto &x:prep.b[v.b])todo<<" "<<x;
                todo<<"\n";prep.opens++;
            }
            if(prep.examined%100000==0){lock_guard<mutex> l(io);cout<<"partial "<<h<<" "<<prep.examined<<" trees "<<prep.trees<<" open "<<prep.opens<<" sec "<<seconds()<<endl;}
        }
        out.close();todo.close();assert(out&&todo);
        lock_guard<mutex> l(io);
        cout<<"part "<<h<<" tried "<<prep.examined<<" trees "<<prep.trees<<" nodes "<<prep.nodes<<" sat "<<prep.sat<<" cut "<<prep.cuts<<" open "<<prep.opens<<" sec "<<seconds()<<endl;
    });
    for(auto &x:pool)x.join();
}
