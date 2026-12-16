// Discovery enumeration of the 10-regular (4,5) graphs on 21 vertices.
#include "samples.hpp"
using namespace Local;
mutex examples;ofstream fout;

struct Choices {
    u64 a[4]{};
    void put(int j){assert(0<=j&&j<256);a[j/64]|=bit(j%64);}
    int size()const{return count1(a[0])+count1(a[1])+count1(a[2])+count1(a[3]);}
    void meet(const Choices &b){for(int j=0;j<4;j++)a[j]&=b.a[j];}
    template<class F>void visit(F func)const{
        for(int j=0;j<4;j++)for(u64 b=a[j];b;)func(j*64+take(b));
    }
};
struct PairOptions : Options{
    Choices all[5]{};
    int excess[10][10]{};
    u32 tight[10]{};
    struct Next {Choices adj[5];};
    vector<Next> next[5];
    void prepare(const Table &table,const G &d,int k){
        setup(table,d,k);
        fill_n(tight,10,0);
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
        // All row domains must have their final indices before constructing pairs.
        for(int p=1;p<=4;p++){
            all[p]={};
            next[p].clear();next[p].resize(row[p].size());
            for(int i=0;i<int(row[p].size());i++){
                all[p].put(i);u32 w=row[p][i];u64 h=key[p][w];
                for(int q=1;q<=4;q++)for(int j=0;j<int(row[q].size());j++){
                    u32 v=row[q][j];
                    if(table.member(h|(_pext_u32(v,w)+1))&&table.member(key[q][v]|(_pext_u32(w,v)+1)))
                        next[p][i].adj[q].put(j);
                }
            }
        }
    }
};
struct Proof{
    const Table &table;
    const Pattern &p;
    const G &d;
    const PairOptions &opt;
    vector<u8> &out;
    int minM;
    int n;
    u32 row[13]{},col[10]{},word[13]{};
    Stats st;
    Proof(const Table&t,const Pattern&b,const G&d,const PairOptions&o,vector<u8>&stream,int m):
        table(t),p(b),d(d),opt(o),out(stream),minM(m),n(p.c.n){}
    bool done()const{
        for(int j=0;j<d.n;j++){
            int m=0;
            for(u32 a=d.r[j];a;){
                int u=take(a);m+=count1(d.r[j]&d.r[u])+count1(col[j]&col[u]);
            }
            for(u32 a=col[j];a;){
                int u=take(a);m+=count1(row[u]&d.r[j])+count1(p.r[u]&col[j]);
            }
            if(m<2*minM)return true;
        }
        return false;
    }
    bool blue(u32 earlier,u32 w)const{
        for(u32 s=earlier;s;){
            int i=take(s);u32 A=d.all()&~(row[i]|w);
            if(opt.blue3[A])return true;
            for(u32 u=s&~p.r[i];u;){
                int b=take(u);u32 B=A&~row[b];
                if(opt.blue2[B])return true;
                for(u32 z=u&~(p.r[i]|p.r[b]);z;)if(B&~row[take(z)])return true;
            }
        }
        return false;
    }
    bool red(u32 w,u32 used)const{
        for(u32 a=d.all()&~w;a;){
            int i=take(a);
            for(u32 b=d.r[i]&a;b;){
                int j=take(b);
                if(count1(used&~(col[i]|col[j]))>=opt.excess[i][j])return true;
            }
        }
        for(u32 z=w;z;){
            int a=take(z);
            for(u32 u=z&d.r[a];u;){
                int b=take(u);
                if(count1(d.r[a]&d.r[b])+count1(col[a]&col[b])>=4)return true;
            }
        }
        return false;
    }
    void run(u32 used,const Choices *choices){
        int depth=count1(used);st.nodes[depth]++;
        u32 need=0,avoid=0;
        for(int j=0;j<d.n;j++){
            int a=d.d[j]+count1(col[j]);
            if(a>n||a+n-depth<10){out.push_back(254);return;}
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
                out.push_back(253);return;
            }
            out.push_back(255);return;
        }
        u32 left=p.c.all()^used;
        int k=-1,minscore=1000000;
        for(u32 z=left;z;){
            int i=take(z);
            int score=choices[i].size()*16-count1(p.r[i]&used);
            if(score<minscore)minscore=score,k=i;
        }
        size_t pos=out.size();out.push_back(0);
        int children=0;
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
            u32 own=0,update[13];
            for(u32 s=used&p.r[k];s;){
                int i=take(s);
                update[i]=insertByte(word[i],(_pext_u32(w,row[i])+1));
                if(!table.member(opt.key[p.d[i]][row[i]]|update[i]))return;
                own=insertByte(own,(_pext_u32(row[i],w)+1));
            }
            if(!table.member(opt.key[deg][w]|own)||blue(used&~p.r[k],w)||red(w,used))return;
            row[k]=w;word[k]=own;
            for(u32 z=used&p.r[k];z;){int i=take(z);swap(word[i],update[i]);}
            for(u32 z=w;z;)col[take(z)]|=1u<<k;
            Choices next[13];
            for(u32 z=left;z;){
                int i=take(z);next[i]=choices[i];
                if(p.r[i]&bit(k))next[i].meet(opt.next[deg][index].adj[p.d[i]]);
            }
            children++;run(used|(1u<<k),next);
            for(u32 z=w;z;)col[take(z)]^=1u<<k;
            for(u32 z=used&p.r[k];z;){int i=take(z);word[i]=update[i];}
        });
        out[pos]=u8(k+16*min(children,14));
    }
    void start(){
        st.cases++;
        Choices choices[13];
        for(int i=0;i<n;i++)choices[i]=opt.all[p.d[i]];
        run(0,choices);
    }
};

int main(int argc,char**argv){
    int workers=atoi(argv[1]);int stride=atoi(argv[2]),limit=atoi(argv[3]);
    auto base=Local::read("../high/privates.txt",10,10);
    fout.open("regular21.txt");assert(fout);
    assert(argc>4&&workers>0&&stride==1&&limit==0);
    for(int loop=4;loop<argc;loop++){
        int m=atoi(argv[loop]);auto g=Local::read("../r35.txt",10,10,m);
        Table table(g);vector<Pattern> patterns;
        for(auto& a:g)if(a.e==m)patterns.emplace_back(a);
        cout<<"minimum "<<m<<" hosts "<<g.size()<<" sides "<<patterns.size()<<" table "<<table.entries.size()<<" sec "<<seconds()<<endl;
        vector<G> ds;for(auto &d:base)if(d.e==m+5)ds.push_back(d);
        minstd_rand rand(917);shuffle(ds.begin(),ds.end(),rand);int tot=int(ds.size());
        if(limit&&limit<tot)ds.resize(limit);
        ofstream tally("regular"+to_string(m)+".counts");assert(tally);
        atomic<int> at{0},completed{0};mutex mu;vector<thread> pool;Stats total;double begin=seconds();
        for(int i=0;i<workers;i++)pool.emplace_back([&]{
            PairOptions op;Stats st;
            for(;;){
                int j=at.fetch_add(stride);if(j>=int(ds.size()))break;
                auto &d=ds[j];bool impossible=false;
                for(int i=0;i<d.n;i++)for(u32 z=d.r[i];z;){
                    int h=take(z);if(d.d[i]+d.d[h]<6+count1(d.r[i]&d.r[h]))impossible=true;
                }
                if(impossible){lock_guard<mutex> lock(mu);tally<<d.no<<" -\n";completed++;continue;}
                op.prepare(table,d,10);
                vector<u8> out;ostringstream log;log<<d.no;
                for(auto &p:patterns){
                    out.clear();Proof h(table,p,d,op,out,m);h.start();st.add(h.st);log<<" "<<h.st.n()<<","<<h.st.open;
                }
                lock_guard<mutex> lock(mu);
                tally<<log.str()<<"\n";
                if((++completed)%1000==0)cout<<"order "<<m<<" records "<<completed<<"/"<<tot<<" elapsed "<<seconds()-begin<<endl;
            }
            lock_guard<mutex> lock(mu);total.add(st);
        });
        for(auto &q:pool)q.join();tally.close();assert(tally&&completed==tot);
        cout<<"threshold "<<m<<" sampled "<<(ds.size()+stride-1)/stride<<" of "<<tot<<" elapsed "<<seconds()-begin<<" sec "<<seconds()<<endl;
        total.show();cout<<flush;
    }
    fout.close();assert(fout);
}
