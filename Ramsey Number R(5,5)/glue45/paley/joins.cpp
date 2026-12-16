#include "p17.hpp"
#include "../tree.hpp"
using Contacts=array<u32,6>;
struct Search17{
    vector<Contacts> store;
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
        if(h==n){histogram[sum]++;Contacts v{};copy_n(rows,n,v.begin());store.push_back(v);return;}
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
                if(cut)return;
            }
        }
    }
};

// Marked overlap L on six vertices, given in red. Either private side is P17.
// A row is the mask of BLUE contacts from an L vertex to one private side.
struct PairLimit{u32 set;int cap;};
struct Offers{
    Contacts s;
    array<u8,41> cost{};
    int types[6]{};
};
struct Branch{
    const Shape &g;
    vector<Offers> rows;
    vector<Side> sides;
    map<Side,int> ids;
    vector<PairLimit> tests;
    int d[6],lim;
    unordered_map<u64,int> cache;
    u64 pairs=0,kept=0,tested=0,open=0,hits=0,nodes=0,sat=0,cut=0;
    Branch(const Shape &a,const vector<Contacts> &data,int bound):g(a),lim(bound){
        assert(g.n==6);
        for(int i=0;i<6;i++){
            d[i]=count1(a.r[i]);
            tests.push_back({1u<<i,24-d[i]});
        }
        for(int k=0;k<6;k++)for(int j=0;j<k;j++)if(a.adj(k,j)){
            u32 s=a.r[k]&a.r[j];
            tests.push_back({u32(bit(k)|bit(j)),13-count1(s)});
            for(u32 w=s&low(j);w;){
                int i=take(w);
                tests.push_back({u32(bit(i)|bit(j)|bit(k)),4-count1(s&a.r[i])});
            }
        }
        assert(tests.size()<=41);
        sides.emplace_back();
        for(auto &s:data){
            Offers h;h.s=s;
            int k=0;
            for(auto t:tests){
                u32 v=PALL;
                for(auto f=t.set;f;)v&=~s[take(f)];
                h.cost[k++]=count1(v);
            }
            rows.push_back(h);
        }
    }
    int side(Offers &a,int z){
        if(a.types[z])return a.types[z];
        Link G;
        // Vertices 0..16 in P, 17..22 in L
        for(int i=0;i<17;i++)G.red[i]=P.r[i];
        for(int j=0;j<6;j++){
            u32 c=PALL^a.s[j];G.red[17+j]=c|(g.r[j]<<17);
            for(u32 v=c;v;)G.red[take(v)]|=1u<<(17+j);
        }
        Side h;h.m=d[z];h.n=h.m+a.cost[z];h.rows.fill(~0u);
        vector<u32> cells;
        for(u32 t=g.r[z];t;)cells.push_back(1u<<(17+take(t)));
        cells.push_back(PALL^a.s[z]);
        h.canon(G,cells);
        auto [pos,fresh]=ids.try_emplace(h,int(sides.size()));
        if(fresh)sides.push_back(h);
        return a.types[z]=pos->second;
    }
    bool tryboard(Offers &a,Offers &b,ostream &proof){
        array<int,6> order;
        for(int z=0;z<6;z++){
            int n=d[z]+a.cost[z]+b.cost[z];
            assert(n<=24);
            int score=5*d[z]+n+4*(n>=22)+7*(n>=23)+4*(n>=24);
            order[z]=z-8*score;
        }
        sort(order.begin(),order.end());
        for(int id:order){
            int z=id&7,n=d[z]+a.cost[z]+b.cost[z];
            if(d[z]<2||n<20)continue;
            int v=side(a,z),w=side(b,z);if(v>w)swap(v,w);
            auto [it,fresh]=cache.try_emplace((u64(v)<<32)|w,-1);
            if(fresh){
                Board board(sides[v],sides[w]);auto clauses=formula(board);
                Search solver(board.x*board.y,clauses,lim);
                int r=solver.run();it->second=r;
                if(!r){
                    proof<<board<<" "<<solver.proof()<<"\n";
                    hits++;nodes+=solver.visited;
                }else if(r==1)sat++;else cut++;
            }
            if(it->second==0)return true;
        }
        return false;
    }
    void run(int stride,ostream& proof,ostream& todo,u64 maxsample){
        int n=int(rows.size());int words=(n+63)/64;
        vector<vector<vector<u64>>> allowed;
        int total=0;for(int z=0;z<6;z++)total+=24-d[z];total-=2;
        for(int i=0;i<int(tests.size());i++){
            auto &f=tests[i];auto &q=allowed.emplace_back(f.cap+1,vector<u64>(words));
            for(int j=0;j<n;j++)if(rows[j].cost[i]<=f.cap)q[rows[j].cost[i]][j/64]|=bit(j%64);
            for(int h=1;h<=f.cap;h++)for(int j=0;j<words;j++)q[h][j]|=q[h-1][j];
        }
        minstd_rand rng(g.number);
        pairs=u64(n)*(n+1)/2;
        for(int i=0;i<n;i++){
            auto &a=rows[i];
            const u64 *ms[41];int ct=0;
            bool bad=false;int s1=0;
            for(int h=0;h<int(tests.size());h++){
                if(h<6)s1+=a.cost[h];
                int value=tests[h].cap-a.cost[h];
                if(value<0){bad=true;break;}
                ms[ct++]=allowed[h][value].data();
            }
            if(bad)continue;
            for(int j=i/64;j<words;j++){
                u64 set=j==i/64?~low(i%64):~u64(0);
                for(int h=0;h<ct&&set;h++)set&=ms[h][j];
                while(set){
                    int k=64*j+take(set);
                    auto &b=rows[k];
                    int s=s1;
                    for(int z=0;z<6;z++)s+=b.cost[z];
                    if(s>total)continue;
                    kept++;
                    if(stride!=1 && rng()%stride)continue;
                    tested++;
                    if(!tryboard(a,b,proof)){todo<<i<<" "<<k<<"\n";open++;}
                    if(maxsample && tested>=maxsample)return;
                }
            }
        }
    }
};
int main(int argc,char **argv){
    // workers max children budget per local tree, sample denominator, sample cap, file stem, shape ids
    if(argc<7)return 2;
    int cpus=atoi(argv[1]),bound=atoi(argv[2]),stride=atoi(argv[3]);
    u64 maxsample=stoull(argv[4]);
    string prefix=argv[5];P.init();auto menu=shapes(6);atomic<int> at{6};mutex io;
    vector<thread> pool;
    cout<<"id word assignments raw kept sample trees nodes sat cap open seconds"<<endl;
    for(int k=0;k<cpus;k++)pool.emplace_back([&](){
        while(true){
            int id=at.fetch_add(1);if(id>=argc)break;
            const auto &g=menu.at(atoi(argv[id])-1);
            Search17 s(g,0,200000000);s.visit(0);if(s.cut)abort();
            Branch p(g,s.store,bound);
            string name=prefix+to_string(g.number);
            ofstream proof(name+".trees"),todo(name+".open");assert(proof&&todo);
            p.run(stride,proof,todo,maxsample);
            proof.close();todo.close();assert(proof&&todo);
            lock_guard<mutex> guard(io);
            cout<<g.number<<" "<<g.word()<<" "<<p.rows.size()<<" "<<p.pairs<<" "<<p.kept<<" "<<p.tested<<" "<<p.hits<<" "<<p.nodes<<" "<<p.sat<<" "<<p.cut<<" "<<p.open<<" "<<seconds()<<endl;
        }
    });
    for(auto &t:pool)t.join();
}
