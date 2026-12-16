#include "filter.hpp"
int main(int argc,char**argv){
    int cpus=argc>1?atoi(argv[1]):4;
    int step=argc>2?atoi(argv[2]):1;
    int lim=argc>3?atoi(argv[3]):242;
    readentries();
    auto groups=read_table();mutex lock;
    vector<u64> sc(groups.size()+1);
    cout<<"type code L_edges deg aut marks hits max_e sec\n";
    process(groups,cpus,[&](int i,u32 w,const vector<Mark> &v,int threadnum){
        Summary s(i,w,v,lim);u64 hits=0;
        s.enumerate([&](int x,int p,int y,u64 bits){hits+=count1(bits);},step);
        sc[i]=hits;
        lock_guard<mutex> g(lock);
        cout<<i<<" "<<w<<" "<<count1(w)<<" ";
        for(auto v:s.f.r)cout<<count1(v);
        cout<<" "<<s.f.orientations.size()<<" "<<s.n<<" "<<hits<<" "<<v.front().edges<<" "<<seconds()<<endl;
    });
    cerr<<"possible "<<count_if(sc.begin(),sc.end(),[](u64 x){return x!=0;})<<" total "<<accumulate(sc.begin(),sc.end(),u64(0))<<" time "<<seconds()<<endl;
}
