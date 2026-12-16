// Generator for the two local triangle ceilings. Untrusted, including the input lists.
// Each proof byte nominates a row or an immediate contradiction.
// The verifier regenerates catalogues and computes feasibility for every row independently.
#include "local.hpp"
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
    struct Next {Choices adj[5];};
    vector<Next> next[5];
    void prepare(const Table &table,const G &d,int k){
        setup(table,d,k);
        for(int p=2;p<=4;p++){
            all[p]={};
            next[p].clear();next[p].resize(row[p].size());
            for(int i=0;i<int(row[p].size());i++){
                all[p].put(i);u32 w=row[p][i];u64 h=key[p][w];
                for(int q=2;q<=4;q++)for(int j=0;j<int(row[q].size());j++){
                    u32 v=row[q][j];
                    if((v&w)&&table.member(h|_pext_u32(v,w))&&table.member(key[q][v]|_pext_u32(w,v)))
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
    bool red(u32 w)const{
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
                update[i]=insertByte(word[i],_pext_u32(w,row[i]));
                if(!table.member(opt.key[p.d[i]][row[i]]|update[i]))return;
                own=insertByte(own,_pext_u32(row[i],w));
            }
            if(!table.member(opt.key[deg][w]|own)||blue(used&~p.r[k],w)||red(w))return;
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
bool selected(const G &c,const G &d,int host){
    int k=c.n;
    if(max(10*d.n-2*d.e,9*k-2*c.e)>min(k*d.n-2*d.e,(k-1)*k-2*c.e))return false;
    if(k==10){
        int s=0;for(int i=0;i<k;i++)s+=3*c.d[i]*c.d[i]+(host-30)*c.d[i];
        if(6*d.t<s)return false;
    }
    return true;
}
int main(int argc,char **argv){
    int threads=argc>1?atoi(argv[1]):5;
    int minK=argc>2?atoi(argv[2]):10;
    int maxK=argc>3?atoi(argv[3]):13;
    int m=18;
    auto all=Local::read("../r35.txt",10,maxK,m);
    auto base=Local::read("privates.txt",6,10);
    {
        ofstream f("parts18.txt");
        for(auto &g:all){
            Pattern p(g);
            f<<"C "<<g.n;for(int i=0;i<g.n;i++)f<<" "<<p.r[i];f<<"\n";
        }
        for(auto &g:base){
            f<<"D "<<g.n;for(int i=0;i<g.n;i++)f<<" "<<g.r[i];f<<"\n";
        }
    }
    Table table(all);
    cout<<"index "<<table.entries.size()<<" "<<seconds()<<endl;
    for(int k=minK;k<=maxK;k++)for(int host=20;host<=21;host++){
        string filename="b18_p"+to_string(host)+"_"+to_string(k);
        fout.open(filename+".open");
        vector<Pattern> pat;for(auto &c:all)if(c.n==k)pat.emplace_back(c);
        vector<G> d;for(auto &q:base)if(q.n==host-k-1)d.push_back(q);
        vector<vector<u8>> bytes(d.size());
        mutex mu;Stats total;
        atomic<int> at{0};vector<thread> jobs;
        for(int proc=0;proc<threads;proc++)jobs.emplace_back([&]{
            Stats st;PairOptions op;
            for(;;){
                int id=at.fetch_add(1);if(id>=int(d.size()))break;
                auto &q=d[id];bool set=false;
                for(auto &p:pat)if(selected(p.c,q,host)){
                    if(!set){op.prepare(table,q,k);set=true;}
                    Proof z(table,p,q,op,bytes[id],m);z.start();st.add(z.st);
                }
            }
            lock_guard<mutex> l(mu);total.add(st);
        });
        for(auto &t:jobs)t.join();
        fout.close();string name=filename+".proof";
        ofstream f(name,ios::binary);
        for(auto &seq:bytes){
            u64 n=seq.size();
            for(int j=0;j<8;j++)f.put(char(n>>(8*j)));
            if(n)f.write((const char*)seq.data(),n);
        }
        f.close();assert(f);
        cout<<name<<" elapsed "<<seconds()<<endl;
        total.show();cout<<flush;
    }
}
