// Exploratory pilot for the conference-link catalogue.
#include "wide.hpp"
using namespace Local;
mutex examples;ofstream fout;

struct Choices {
    u64 a[8]{};
    void put(int j){assert(0<=j&&j<512);a[j/64]|=bit(j%64);}
    int size()const{int n=0;for(u64 b:a)n+=count1(b);return n;}
    void meet(const Choices &b){for(int j=0;j<8;j++)a[j]&=b.a[j];}
    template<class F>void visit(F func)const{
        for(int j=0;j<8;j++)for(u64 b=a[j];b;)func(j*64+take(b));
    }
};
#include "integral.hpp"
#include "machine.hpp"
struct PairOptions : Options{
    Projector proj;
    const Machine *autom[2048]{};
    u64 flags[2048]{};Residual budget;
    Choices all[5]{};
    int excess[11][11]{};
    u32 tight[11]{};
    struct Next {Choices adj[2][5];};
    vector<Next> next[5];
    bool prepare(const Table &table,const Bundle &bundle,const G &d,int k){
        setup(table,d,k);
        fill_n(tight,11,0);
        for(int i=0;i<d.n;i++)for(u32 z=d.r[i];z;){
            int j=take(z);
            excess[i][j]=d.d[i]+d.d[j]-6-count1(d.r[i]&d.r[j]);
            if(!excess[i][j])tight[i]|=1u<<j;
        }
        for(int p=1;p<=4;p++){
            auto &v=row[p];
            v.erase(remove_if(v.begin(),v.end(),[&](u32 w){
                for(u32 m=d.all()&~w;m;){int i=take(m);if(m&tight[i])return true;}
                return false;
            }),v.end());
        }
        if(!proj.setup(d,row))return false;
        int z=0;budget={};fill_n(flags,2048,0);
        for(int i=0;i<11;i++)for(int j=0;j<i;j++)if(d.a(i,j)){
            int a=count1(d.r[i]&d.r[j]),b=count1(d.r[i]|d.r[j]);
            budget.set(z,4-a);budget.set(z+32,b-6);
            for(int p=1;p<=4;p++)for(u32 w:row[p]){
                if((w>>i&1)&&(w>>j&1))flags[w]|=bit(z);
                if(!(w>>i&1)&&!(w>>j&1))flags[w]|=bit(z+32);
            }
            z++;
        }
        for(int p=1;p<=4;p++)for(u32 w:row[p])
            autom[w]=&bundle.machines.at(u32(key[p][w]>>32));
        // All row domains must have their final indices before constructing pairs.
        for(int p=1;p<=4;p++){
            all[p]={};
            next[p].clear();next[p].resize(row[p].size());
            for(int i=0;i<int(row[p].size());i++){
                all[p].put(i);u32 w=row[p][i];u64 h=key[p][w];
                for(int q=1;q<=4;q++)for(int j=0;j<int(row[q].size());j++){
                    u32 v=row[q][j];
                    int x=proj.label[w],y=proj.label[v];
                    if(proj.after(x,y,0)&&!blue3[d.all()&~(w|v)])next[p][i].adj[0][q].put(j);
                    if(proj.after(x,y,1)&&table.member(h|(_pext_u32(v,w)+1))&&table.member(key[q][v]|(_pext_u32(w,v)+1)))
                        next[p][i].adj[1][q].put(j);
                }
            }
        }
        return true;
    }
};
struct Proof{
    Cholesky gram;
    const Table &table;
    const Pattern &p;
    const G &d;
    const PairOptions &opt;

    int minM,maxTwos;
    int n;
    u32 row[13]{},col[11]{},word[13]{};
    Stats st;
    Proof(const Table&t,const Pattern&b,const G&d,const PairOptions&o,int m,int r):
        table(t),p(b),d(d),opt(o),minM(m),maxTwos(r),n(p.c.n){}
    bool done()const{
        for(int j=0;j<d.n;j++){
            int m=0,twos=0;
            for(u32 a=d.r[j];a;){
                int u=take(a);int z=count1(d.r[j]&d.r[u])+count1(col[j]&col[u]);
                if(z<2||z>4)return true;
                m+=z;twos+=z==2;
            }
            for(u32 a=col[j];a;){
                int u=take(a);int z=count1(row[u]&d.r[j])+count1(p.r[u]&col[j]);
                if(z<2||z>4)return true;
                m+=z;twos+=z==2;
            }
            if(twos>maxTwos||m<30||(m==30&&twos)||(twos==maxTwos&&m<2*minM))return true;
        }
        return false;
    }
    bool blue(u32 earlier,u32 w)const{
        for(u32 s=earlier;s;){
            int i=take(s);u32 A=d.all()&~(row[i]|w);

            for(u32 u=s&~p.r[i];u;){
                int b=take(u);u32 B=A&~row[b];
                if(opt.blue2[B])return true;
                for(u32 z=u&~(p.r[i]|p.r[b]);z;)if(B&~row[take(z)])return true;
            }
        }
        return false;
    }
    void run(u32 used,const Choices *choices,Residual budget){
        int depth=count1(used);st.nodes[depth]++;
        u32 need=0,avoid=0;
        for(int j=0;j<d.n;j++){
            int a=d.d[j]+count1(col[j]);
            if(a>n||a+n-depth<10){return;}
            if(a+n-depth==10)need|=1u<<j;
            if(a==n)avoid|=1u<<j;
        }
        if(n==depth){
            st.full++;
            if(!done()){
                st.open++;
                lock_guard<mutex> lock(examples);
                fout<<n+1+d.n<<" "<<n<<" "<<p.c.no<<" "<<d.no<<" "<<low(n)*2u;
                for(int i=0;i<n;i++)fout<<" "<<(1|(p.r[i]<<1)|(row[i]<<(n+1)));
                for(int j=0;j<d.n;j++)fout<<" "<<((col[j]<<1)|(d.r[j]<<(n+1)));
                fout<<endl;
                return;
            }
            return;
        }
        u32 left=p.c.all()^used;
        int k=-1,minscore=1000000;
        for(u32 z=left;z;){
            int i=take(z);
            int score=choices[i].size()*16-count1(p.r[i]&used);
            if(score<minscore)minscore=score,k=i;
        }

        left^=1u<<k;
        u32 start=0,stop=d.all();
        for(u32 z=used&p.lower[k];z;)start=max(start,row[take(z)]);
        for(u32 z=used;z;){
            int i=take(z);if(p.lower[i]&bit(k))stop=min(stop,row[i]);
        }
        int deg=p.d[k];
        choices[k].visit([&](int index){
            u32 w=opt.row[deg][index];
            if(w<start||w>stop||(need&~w)||(avoid&w))return;
            st.tests[depth]++;
            if(opt.flags[w]&~budget.allowed())return;
            u32 own=1,update[13];
            for(u32 s=used&p.r[k];s;){
                int i=take(s);
                u32 v=row[i];
                update[i]=opt.autom[v]->go(word[i],_pext_u32(w,v));
                if(!update[i])return;
                own=opt.autom[w]->go(own,_pext_u32(v,w));
                if(!own)return;
            }
            if(blue(used&~p.r[k],w))return;
            if(!gram.add(opt.proj,depth,opt.proj.label[w],k,p.r[k]))return;
            row[k]=w;word[k]=own;
            for(u32 z=used&p.r[k];z;){int i=take(z);swap(word[i],update[i]);}
            for(u32 z=w;z;)col[take(z)]|=1u<<k;
            Choices next[13];bool failed=false;
            for(u32 z=left;z;){
                int i=take(z);next[i]=choices[i];
                next[i].meet(opt.next[deg][index].adj[p.r[i]>>k&1][p.d[i]]);
                if(!next[i].size()){failed=true;break;}
            }
            if(!failed){run(used|(1u<<k),next,budget.use(opt.flags[w]));}
            for(u32 z=w;z;)col[take(z)]^=1u<<k;
            for(u32 z=used&p.r[k];z;){int i=take(z);word[i]=update[i];}
        });

    }
    void start(){
        st.cases++;
        Choices choices[13];
        for(int i=0;i<n;i++)choices[i]=opt.all[p.d[i]];
        run(0,choices,opt.budget);
    }
};

vector<G> loadD(){
    ifstream f("../regular/r44_11.g6");assert(f);string line;vector<G> ds;
    while(f>>line){
        G d;d.n=11;d.no=int(ds.size());
        for(int i=0;i<11;i++)for(int j=0;j<i;j++){
            int k=i*(i-1)/2+j;
            if((line[k/6+1]-63)>>(5-k%6)&1)d.r[i]|=1u<<j,d.r[j]|=1u<<i;
        }
        d.stats();ds.push_back(d);
    }
    return ds;
}
int autSize(const G&g){
    int a[10]{};int count=0;
    auto find=[&](auto&&self,int i,u32 rem)->void{
        if(i==10){count++;return;}
        for(u32 v=rem;v;){
            int x=take(v);
            if(g.d[i]!=g.d[x])continue;
            bool ok=true;for(int j=0;j<i;j++)if(g.a(i,j)!=g.a(x,a[j]))ok=false;
            if(!ok)continue;
            a[i]=x;self(self,i+1,rem^(1u<<x));
        }
    };
    find(find,0,1023);return count;
}
int main(int argc,char**argv){
    int workers=atoi(argv[1]);int stride=atoi(argv[2]),limit=atoi(argv[3]);
    auto base=loadD();
    fout.open("rank22.txt");
    int group=atoi(argv[2]);stride=1;
    for(int loop=4;loop<argc;loop++){
        int m=atoi(argv[loop])%100,r=atoi(argv[loop])/100;
        vector<G> g;
        auto twos=[](const G&a){return int(count(a.d,a.d+10,2));};
        for(auto &a:Local::read("../r35.txt",10,10,15)){
            if(*min_element(a.d,a.d+10)<2)continue;
            if((a.e==15&&twos(a))||twos(a)>r||(twos(a)==r&&a.e<m))continue;
            g.push_back(a);
        }
        vector<pair<int,int>> order;
        for(auto &a:g)if(a.e==m&&twos(a)==r)order.emplace_back(-autSize(a),a.no);
        sort(order.begin(),order.end());cout<<"Order";for(auto i:order)cout<<" "<<i.second<<"/"<<-i.first;cout<<endl;
        auto rank=[&](const G&a){for(int i=0;i<int(order.size());i++)if(order[i].second==a.no)return i;return 1000000;};
        for(int start=0;start<int(order.size());start+=group){
        g.erase(remove_if(g.begin(),g.end(),[&](const G&a){return rank(a)<start;}),g.end());
        Table table(g);Bundle bundle(table);vector<Pattern> patterns;
        for(auto& a:g)if(rank(a)>=start&&rank(a)<start+group)patterns.emplace_back(a);
        cout<<"level "<<r<<" minimum "<<m<<" hosts "<<g.size()<<" sides "<<patterns.size()<<" table "<<table.entries.size()<<" sec "<<seconds()<<endl;
        vector<G> ds;for(auto &d:base)if(d.e==m+10){
            int cost=0;for(int i=0;i<11;i++)cost+=(4-d.d[i])*(5-d.d[i]);
            if(2*cost+2*r>10*(m-15))continue;
            ds.push_back(d);
        }
        minstd_rand rand(917);shuffle(ds.begin(),ds.end(),rand);int tot=int(ds.size());
        if(limit&&limit<tot)ds.resize(limit);
        atomic<int> at{0};mutex mu;vector<thread> pool;Stats total;double begin=seconds();
        for(int i=0;i<workers;i++)pool.emplace_back([&]{
            PairOptions op;Stats st;
            for(;;){
                int j=at.fetch_add(stride);if(j>=int(ds.size()))break;
                auto &d=ds[j];bool impossible=false;
                for(int i=0;i<d.n;i++)for(u32 z=d.r[i];z;){
                    int h=take(z);if(d.d[i]+d.d[h]<6+count1(d.r[i]&d.r[h]))impossible=true;
                }
                if(impossible)continue;
                if(!op.prepare(table,bundle,d,10))continue;

                for(auto &p:patterns){
                    Proof h(table,p,d,op,m,r);h.start();st.add(h.st);
                }
            }
            lock_guard<mutex> lock(mu);total.add(st);
        });
        for(auto &q:pool)q.join();
        cout<<"threshold "<<m<<" sampled "<<(ds.size()+stride-1)/stride<<" of "<<tot<<" elapsed "<<seconds()-begin<<" sec "<<seconds()<<endl;
        total.show();cout<<flush;
        }
    }
}
