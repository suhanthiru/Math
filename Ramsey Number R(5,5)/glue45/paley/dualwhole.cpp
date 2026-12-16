#include "mix7.hpp"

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

struct Trial{
    int k;Tuples a,b;
    Side graph(const Shape& g,const Graph16& p,bool right)const{
        int n=right?17:16;
        Side v{};v.n=7+n;v.m=7;
        for(int i=0;i<n;i++)v.rows[i+7]=(right?P.r[i]:p.red[i])<<7;
        for(int i=0;i<7;i++){
            u32 x=u32(low(n))^(right?b[i]:a[i]);
            v.rows[i]=g.r[i]|(x<<7);
            for(;x;)v.rows[7+take(x)]|=1u<<i;
        }
        return v;
    }
    void write(ostream &out)const{
        out<<k;for(auto x:a)out<<" "<<x;for(auto x:b)out<<" "<<x;
    }
};
int main(int argc,char **argv){
    if(argc!=6)return 2;
    Shape g(7,atoi(argv[1]));int cpus=atoi(argv[2]),cap=atoi(argv[3]);
    string stem=argv[5];
    ifstream f(argv[4]);assert(f);
    vector<Trial> tasks;Trial v;
    while(f>>v.k){
        for(auto &x:v.a)f>>x;for(auto &x:v.b)f>>x;
        assert(f);tasks.push_back(v);
    }
    assert(f.eof());P.init();auto pri=sixteen();
    ofstream proof(stem+".all"),todo(stem+".rest");
    cout<<"input "<<tasks.size()<<" cases"<<endl;
    vector<thread> pool;mutex mu;
    atomic<int> at{0},solved{0},sat{0},cut{0};atomic<u64> total{0};
    for(int i=0;i<cpus;i++)pool.emplace_back([&]{
        for(;;){
            int j=at.fetch_add(1);if(j>=int(tasks.size()))break;
            auto &t=tasks[j];const auto &p=pri.at(t.k);
            auto g1=t.graph(g,p,false),g2=t.graph(g,p,true);
            auto clauses=big(Board(g1,g2));
            Search solver(16*17,clauses,cap,2);int ans=solver.run();
            total+=solver.visited;
            lock_guard<mutex> guard(mu);
            if(ans==0){solved++;t.write(proof);proof<<" "<<solver.proof()<<"\n";}
            else{if(ans==1)sat++;else cut++;t.write(todo);todo<<"\n";}
            if((j+1)%1000==0)cout<<j+1<<" solved "<<solved<<" sat "<<sat<<" cut "<<cut<<" seconds "<<seconds()<<endl;
        }
    });
    for(auto &v:pool)v.join();
    proof.close();todo.close();assert(proof&&todo);
    cout<<"done "<<solved<<" sat "<<sat<<" cut "<<cut<<" visited "<<total<<" sec "<<seconds()<<endl;
}
