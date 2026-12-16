#include "p17.hpp"
struct Search17{
    const Shape& g;
    int n;
    Labels p;
    int index[7]{},minrow[7]{};
    int summin;
    u32 rows[7]{};
    u64 generated[8]{},examined=0,wrapper_cap;
    int histogram[50]{};
    vector<int> stabilizer[8];
    int sum=0;
    bool cut=false;
    Search17(const Shape& s,int bound,u64 lim):g(s),n(s.n),p(s.ordering()),summin(bound),wrapper_cap(lim){
        for(int i=0;i<n;i++)minrow[i]=8-n+count1(g.r[i]);
        for(int i=0;i<136;i++)stabilizer[0].push_back(i);
        for(int i=1;i<=n;i++)stabilizer[i].reserve(136);
    }
    void visit(int h){
        generated[h]++;
        if(h==n){histogram[sum]++;return;}
        int v=p[h];
        int threshold=max(minrow[v],summin-8*(n-1-h)-sum);if(threshold>8)return;
        int stop=P.end[threshold];
        const Bits *ok[7];
        u32 forbid=0,edge_sets[21];int count=0;
        for(int i=0;i<h;i++){
            int u=p[i];
            bool red=g.adj(v,u);
            ok[i]=&P.ok[red][index[u]];
            for(int j=0;j<i;j++){
                int w=p[j];
                if(g.adj(u,w)!=red||g.adj(v,w)!=red)continue;
                if(red)edge_sets[count++]=PALL^(rows[u]|rows[w]);
                else forbid|=rows[u]&rows[w];
            }
        }
        u32 must=0; // red four in L cannot have a common red neighbour
        for(u32 set=0;set<bit(h);set++)if(count1(set)==3){
            u32 x=1u<<v,a=PALL;
            for(u32 t=set;t;){int u=p[take(t)];x|=1u<<u;a&=~rows[u];}
            if(g.clique(x,true))must|=a;
        }
        if(must&forbid)return;
        for(int k=0;k*64<stop;k++){
            u64 m=~u64(0);
            for(int i=0;i<h;i++)m&=(*ok[i])[k];
            while(m){
                int a=k*64+take(m);
                if(a>=stop)return;
                if(!h && P.rows[a]==11683)continue;
                examined++;
                if(examined>wrapper_cap){cut=true;return;}
                u32 q=P.rows[a];
                if((q&forbid)||(must&~q))continue;
                bool bad=false;
                for(int i=0;i<count;i++)if(P.r2[edge_sets[i]&~q]){bad=true;break;}
                if(bad)continue;
                if(stabilizer[h].size()>1){
                    auto &dest=stabilizer[h+1];dest.clear();
                    for(int z:stabilizer[h]){
                        int b=P.orbit[a][z];
                        if(b<a){bad=true;break;}
                        if(a==b)dest.push_back(z);
                    }
                    if(bad)continue;
                }else stabilizer[h+1].clear();
                sum+=count1(q);rows[v]=q;index[v]=a;visit(h+1);sum-=count1(q);
                if(cut||generated[n])return;
            }
        }
    }
};
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):6;
    int cpus=argc>2?atoi(argv[2]):4;
    u64 cap=argc>3?stoull(argv[3]):2000000;
    int minblue=argc>4?atoi(argv[4]):0;
    P.init();auto list=shapes(n);mutex lock;
    cerr<<"Ready "<<list.size()<<" shapes "<<seconds()<<endl;
    vector<thread> workers;
    atomic<int> at{0};
    cout<<"id word red degrees aut threshold examined cut partial_nodes total e sec masks\n";
    for(int i=0;i<cpus;i++)workers.emplace_back([&]{
        for(;;){
            int j=at.fetch_add(1);if(j>=int(list.size()))break;
            auto &g=list[j];
            if(g.number!=20&&g.number!=23&&g.number!=59)continue;
            int bias=68+n*(n-1)/2-count1(g.word());
            int target=minblue-bias;
            double start=seconds();
            Search17 s(g,target,cap);auto it=find(s.p.begin(),s.p.begin()+n,0);rotate(s.p.begin(),it,it+1);
            s.visit(0);
            int best=0;for(int j=0;j<50;j++)if(s.histogram[j])best=bias+j;
            lock_guard<mutex> guard(lock);
            cout<<g.number<<" "<<g.word()<<" "<<count1(g.word())<<" "<<g.degrees()<<" "<<g.aut.size()<<" "<<target<<" "<<s.examined<<" "<<s.cut;
            for(int i=1;i<=n;i++)cout<<" "<<s.generated[i];
            cout<<" "<<best<<" "<<seconds()-start;for(int v=0;v<n;v++)cout<<" "<<s.rows[v];cout<<endl;
        }
    });
    for(auto&t:workers)t.join();
    cerr<<"Finished "<<list.size()<<" shapes "<<seconds()<<endl;
}
