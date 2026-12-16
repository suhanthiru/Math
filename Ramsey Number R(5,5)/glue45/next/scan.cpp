#include "links.hpp"
int main(int argc,char**argv){
    int cpus=argc>1?atoi(argv[1]):4;
    readentries();
    vector<Table> tables(cpus);
    vector<thread> workers;
    atomic<int> at{0};
    for(int t=0;t<cpus;t++)workers.emplace_back([&,t]{
        Table &tbl=tables[t];
        for(;;){
            int row=at.fetch_add(1);if(row>=int(entries.size()))break;
            const Rec &g=entries[row];
            g.enumerate([&](u32 mask){
                u32 left=mask^All;
                Ord p{},z{};
                for(auto &u:p)u=take(left);assert(!left);
                auto [w,q]=LGraph(g,p).canon();
                for(int i=0;i<8;i++)z[i]=p[q[i]];
                tbl[w].push_back(Mark{u32(row),z,g.edges});
            });
        }
    });
    for(auto&t:workers)t.join();
    auto &out=tables[0];
    for(int i=1;i<cpus;i++)for(auto &[k,v]:tables[i])out[k].insert(out[k].end(),v.begin(),v.end());
    ofstream db("marks.bin",ios::binary);
    u64 size=0,pairs=0;
    cout<<"id code red_marks d_0...d_7 aut marks total_pairs max_e min_e\n";
    int id=0;
    for(auto &[code,marks]:out){
        sort(marks.begin(),marks.end());
        u32 n=u32(marks.size());LGraph f(code);
        size+=n;int a=int(f.symmetries().size());u64 p=0;
        int j=n;
        for(int i=0;i<int(n);i++){
            while(j>i&&marks[i].edges+marks[j-1].edges<242)--j;
            if(j<=i)break;
            p+=u64(j-i)*a;
        }
        pairs+=p;
        cout<<++id<<" "<<code<<" "<<count1(code)<<" ";
        for(auto s:f.r)cout<<count1(s);
        cout<<" "<<a<<" "<<n<<" "<<p<<" "<<marks.front().edges<<" "<<marks.back().edges<<endl;
        db.write((const char*)&code,4);db.write((const char*)&n,4);
        db.write((const char*)marks.data(),n*sizeof(Mark));
    }
    db.close();assert(db);
    cerr<<"Cases "<<id<<" records "<<size<<" raw "<<pairs<<" time "<<seconds()<<"s\n";
}
