#include "leafdfs.hpp"
using namespace std;
Part c;
u32 first8[8]={};
struct Seed{
    int id;
    u32 own[3]; // connections to the 8-vertex block
    int ext[3]; // H adjacency
    int w; // w-neighbours in H
};
bool maps_to8(const Part& d,u32 subset,int cpoint,int i,int *order){
    if(i==8)return true;
    int a=i+1;
    for(u32 z=subset;z;){
        int v=take(z);bool ok=true;
        if(cpoint!=-1 && d.adj(v,cpoint)!=c.adj(a,9))continue;
        for(int j=0;j<i;j++)if(c.adj(a,j+1)!=d.adj(v,order[j])){ok=false;break;}
        if(ok){order[i]=v;if(maps_to8(d,subset^(1u<<v),cpoint,i+1,order))return true;}
    }
    return false;
}
int main(int argc,char**argv){
    int step=argc>1?atoi(argv[1]):1;
    int cpus=argc>2?atoi(argv[2]):4;
    c=readC()[85];auto ds=readD();Pattern pattern(c);
    for(int i=0;i<10;i++)cerr<<pattern.order[i]<<" ";cerr<<endl;
    atomic<int> at{0};vector<thread> pool;
    mutex lock;Metrics all;
    for(int j=0;j<cpus;j++)pool.emplace_back([&]{
        Options op;Window z1;
        Metrics mine;
        for(;;){
            int k=at.fetch_add(step);if(k>=int(ds.size()))break;
            auto &d=ds[k];
            if(d.e!=26||d.md<3||d.xd>6)continue;
            Gram g(d);if(g.allgap()<0||!op.setup(d))continue;
            for(auto t:op.choices[1]){
                bool cubic=true;
                for(u32 x=t;x;){int j=take(x);if(count1(d.r[j]&t)!=3){cubic=false;break;}}
                if(!cubic||!op.root.feasible(t,1,&z1))continue;
                for(auto w:op.choices[4]){
                    if(count1(t&w)!=3||d.edge(t&w))continue;
                    DFS dfs(d,pattern,op,1000000000000ull,0);
                    if(!z1.feasible(w|2048,3,&dfs.window[2]))continue;
                    dfs.redC[0]=2;dfs.redC[1]=1;dfs.row[0]=t;dfs.row[1]=w;
                    dfs.m.pairs=1;dfs.run(2);mine+=dfs.m;
                    if(dfs.m.ready){
                        lock_guard<mutex> gu(lock);
                        cout<<k<<" "<<t<<" "<<w<<" "<<dfs.m.ready<<" "<<dfs.m.admitted<<endl;
                    }
                }
            }
        }
        lock_guard<mutex> gu(lock);all+=mine;
    });
    for(auto &t:pool)t.join();
    cerr<<all<<seconds()<<endl;
}
