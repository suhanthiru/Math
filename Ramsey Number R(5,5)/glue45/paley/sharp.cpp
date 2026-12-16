#include "p17.hpp"

#include "../form.hpp"
// Return a preorder refutation tree. The leaf value 4095 means that the
// path assignment gives a unit conflict. The left branch sets blue.
struct Search{
    static constexpr int maxvar=290;
    struct Term{int n,last;};
    vector<Term> lens;
    vector<int> focus;
    int depth[291]{};
    int width;
    
    const vector<Clause>& cs;
    vector<int> occ[maxvar][2];
    int val[maxvar],trail[maxvar],head=0,size=0,vars;
    int cap,visited=0;
    vector<u16> tree;
    Search(int v,const vector<Clause>& c,int limit,int w):cs(c),vars(v),cap(limit),width(w){
        focus.reserve(c.size());
        assert(v<maxvar);fill(val,val+maxvar,-1);
        for(int i=0;i<int(c.size());i++){
            auto &q=c[i];int x=0;
            assert(q.n>=1&&q.n<=6);
            for(int j=0;j<q.n;j++){
                int a=q.v[j];assert(a<v);occ[a][q.c].push_back(i);x^=a;
            }
            lens.push_back({q.n,x});if(q.n<=width)focus.push_back(i);
        }
    }
    void assign(int i,int c){
        assert(val[i]<0);val[i]=c;trail[size++]=i;
    }
    bool propagate(){
        while(head<size){
            depth[head]=int(focus.size());int p=trail[head++],c=val[p];bool good=true;
            for(int i:occ[p][c]){
                auto &t=lens[i];t.last^=p;t.n--;if(t.n==width)focus.push_back(i);
                if(t.n==1){
                    if(val[t.last]<0)assign(t.last,1-c);
                    else if(val[t.last]==c)good=false;
                }else if(t.n==0)good=false;
            }
            if(!good)return false;
        }
        return true;
    }
    void undo(int k){
        while(head>k){
            int p=trail[--head];focus.resize(depth[head]);
            for(int i:occ[p][val[p]]){
                lens[i].n++;lens[i].last^=p;
            }
        }
        while(size>k)val[trail[--size]]=-1;
    }
    int choose(bool all=false){
        int score[maxvar][2]={};
        const int count=all?int(cs.size()):int(focus.size());
        for(int it=0;it<count;it++){
            int i=all?it:focus[it];
            int n=lens[i].n;
            if(n<2)continue;
            auto &q=cs[i];
            bool sat=false;
            for(int j=0;j<q.n;j++)if(val[q.v[j]]==1-q.c){sat=true;break;}
            if(sat)continue;
            int d=1<<(2*(6-n));
            for(int j=0;j<q.n;j++)if(val[q.v[j]]<0)score[q.v[j]][q.c]+=d;
        }
        long long best=0;int pick=-1;
        for(int k=0;k<vars;k++)if(val[k]<0){
            long long a=score[k][0],b=score[k][1],p=(a+16)*(b+16)-256;
            if(p>best){best=p;pick=k;}
        }
        if(pick<0&&!all)return choose(true);
        return pick;
    }
    // 0 UNSAT, 1 SAT, 2 resource cap. Only 0 yields a certificate.
    int dfs(){
        if(++visited>cap)return 2;
        if(!propagate()){tree.push_back(4095);return 0;}
        int i=choose();if(i<0)return 1;
        int k=size;
        tree.push_back(u16(i));
        for(int c=0;c<2;c++){
            assign(i,c);int ans=dfs();undo(k);
            if(ans)return ans;
        }
        return 0;
    }
    int run(){
        for(auto &q:cs)if(q.n==1){
            if(val[q.v[0]]==q.c){tree.push_back(4095);return 0;}
            if(val[q.v[0]]<0)assign(q.v[0],1-q.c);
        }
        return dfs();
    }
    string proof(){
        string result;result.reserve(3*tree.size());
        for(auto v:tree){result.push_back("0123456789abcdef"[v>>8]);result.push_back("0123456789abcdef"[(v>>4)&15]);result.push_back("0123456789abcdef"[v&15]);}
        return result;
    }
};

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
        for(int i=0;i<n;i++)minrow[i]=2+count1(g.r[i]);
        for(int i=0;i<136;i++)stabilizer[0].push_back(i);
        for(int i=1;i<=n;i++)stabilizer[i].reserve(136);
    }
    void visit(int h){
        generated[h]++;
        if(h==n){histogram[sum]++;Contacts v{};v.fill(PALL);copy_n(rows,n,v.begin());store.push_back(v);return;}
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
vector<Clause> big(const Board& f){
    vector<Clause> cs;
    auto gen=[](const array<u32,24>& rows,int m,int n,bool r,int t,u32 z){
        vector<u32> list;
        u32 candidates=u32(low(m+n)^low(m));
        for(u32 w=z;w;){int i=take(w);candidates&=r?rows[i]:~rows[i];}
        auto dfs=[&](auto &&rec,u32 mask,u32 rest,int left)->void{
            if(left==0){list.push_back(mask>>m);return;}
            while(count1(rest)>=left){
                int h=take(rest);rec(rec,mask|(1u<<h),rest&(r?rows[h]:~rows[h]),left-1);
            }
        };
        dfs(dfs,0,candidates,t);
        return list;
    };
    for(int c=0;c<=1;c++){
        int n=5;
        for(u32 z=0;z<bit(f.m);z++){
            int rest=n-count1(z);if(rest<2)continue;
            bool ok=true;
            for(u32 r=z;r;){
                int i=take(r);if((c?~f.a[i]:f.a[i])&r){ok=false;break;}
            }
            if(!ok)continue;
            for(int k=1;k<rest;k++){
                auto left=gen(f.a,f.m,f.x,c,k,z);
                auto right=gen(f.b,f.m,f.y,c,rest-k,z);
                for(auto A:left)for(auto B:right){
                    Clause q{c,0,{}};
                    for(u32 s=A;s;){
                        int i=take(s);
                        for(u32 u=B;u;)q.v[q.n++]=u16(i*f.y+take(u));
                    }
                    cs.push_back(q);
                }
            }
        }
    }
    return cs;
}

Side whole(const Shape& g,const Contacts &rows){
    Side h{};h.n=17+g.n;h.m=g.n;
    for(int i=0;i<17;i++)h.rows[i+g.n]=P.r[i]<<g.n;
    for(int j=0;j<g.n;j++){
        u32 mask=PALL^rows[j];
        h.rows[j]=g.r[j]|(mask<<g.n);
        for(u32 bits=mask;bits;)h.rows[g.n+take(bits)]|=bit(j);
    }
    return h;
}
int main(int argc,char**argv){
    if(argc!=10){cerr<<"usage: solve type cpus limit cap name input mode\n";return 2;}
    int id=atoi(argv[1]),cpus=atoi(argv[2]),lim=atoi(argv[3]),maxcases=atoi(argv[4]),partial=atoi(argv[7]);
    P.init();Shape g(atoi(argv[8]),id);
    string prefix=argv[5];
    ifstream file(argv[6]);assert(file);
    Search17 gen(g,0,200000000);gen.visit(0);assert(!gen.cut);
    int x,y;vector<pair<int,int>> jobs;
    while(file>>x>>y)jobs.emplace_back(x,y);
    assert(file.eof());
    unsigned n=jobs.size();if(maxcases>0)n=min(n,unsigned(maxcases));
    cout<<"word "<<g.word()<<" rows "<<gen.store.size()<<" cases "<<jobs.size()<<" testing "<<n<<endl;
    mutex guard;vector<thread> pool;
    atomic<u32> next{0};
    atomic<u64> hits{0},fail{0},cut{0},nodes{0};
    ofstream proof(prefix+".all"),todo(prefix+".open");assert(proof&&todo);
    for(int d=0;d<cpus;d++)pool.emplace_back([&](){
        while(true){
            unsigned ix=next.fetch_add(1);if(ix>=n)return;
            auto[i,j]=jobs[ix];
            const auto &a=gen.store.at(i),&b=gen.store.at(j);
            auto u=whole(g,a),v=whole(g,b);auto f=big(Board(u,v));
            auto attempt=[&](u32 s,u32 t)->bool{
                vector<Clause> small;
                if(s!=PALL||t!=PALL){
                    for(auto &cl:f){
                        bool ok=true;for(int k=0;k<cl.n;k++){
                            int x=cl.v[k]/17,y=cl.v[k]%17;
                            if((s>>x&1)==0||(t>>y&1)==0){ok=false;break;}
                        }
                        if(ok)small.push_back(cl);
                    }
                }
                bool full=s==PALL&&t==PALL;
                Search solver(289,full?f:small,lim,atoi(argv[9]));int result=solver.run();
                nodes+=solver.visited;
                if(!result){
                    hits++;lock_guard<mutex> l(guard);
                    for(auto x:a)proof<<x<<" ";for(auto x:b)proof<<x<<" ";
                    proof<<solver.proof()<<"\n";return true;
                }
                if(full){if(result==1)fail++;else cut++;}
                return false;
            };
            bool ok=false;
            if(partial){
                int z=0;auto val=[&](int v){return count1(g.r[v])*4-count1(a[v])-count1(b[v]);};
                for(int j=1;j<g.n;j++)if(val(j)>val(z))z=j;
                ok=attempt(PALL^a[z],PALL^b[z]);
            }
            if(!ok)ok=attempt(PALL,PALL);
            if(!ok){
                lock_guard<mutex> l(guard);todo<<i<<" "<<j<<endl;
            }
            if((ix+1)%1000==0){
                lock_guard<mutex> l(guard);cout<<ix+1<<" proved "<<hits<<" nodes "<<nodes<<" sat "<<fail<<" cutoff "<<cut<<" time "<<seconds()<<endl;
            }
        }
    });
    for(auto &v:pool)v.join();
    proof.close();todo.close();assert(proof&&todo);
    cout<<"final proved "<<hits<<" nodes "<<nodes<<" SAT "<<fail<<" cutoff "<<cut<<" seconds "<<seconds()<<endl;
}
