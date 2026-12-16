#include "base.hpp"
#include<thread>
#include<atomic>
constexpr u32 All=(1u<<24)-1;
struct Rec{
    u32 b[24]{},r[24]{};
    int edges=0;
    Rec(const string& s){
        for(int i=0;i<24;++i){
            for(int j=0;j<i;++j){
                int k=pairid(i,j);bool blue=(s[k/6+1]-63)>>(5-k%6)&1;
                auto g=blue?b:r;g[i]|=1u<<j;g[j]|=1u<<i;edges+=blue;
            }
        }
    }
    bool tri(u32 v)const{
        while(v){
            int i=take(v);u32 w=v&r[i];while(w)if(r[take(w)]&w)return true;
        }
        return false;
    }
    bool four(u32 v)const{
        while(v){int i=take(v);if(tri(v&r[i]))return true;}
        return false;
    }
    template<typename Visit> void enumerate(Visit f)const{
        u32 a=All;
        auto ext=[&](auto&&go,int s,u32 base,u32 y,u32 x,int needed)->void{
            while(count1(x)>=needed){
                int q=take(x);
                if(tri(r[q]&y))continue;
                u32 both=y|base;
                if(count1(r[q]&both)>8||count1(b[q]&both)>8)continue;
                u32 z=y|(1u<<q);
                if(needed>1){go(go,s,base,z,x,needed-1);continue;}
                u32 p=base|z;
                bool ok=true;
                for(u32 t=p;t;){int d=count1(b[take(t)]&p);if(d<7||d>8){ok=false;break;}}
                if(ok&&!four(p))f(p);
            }
        };
        for(int k=0;k<=8;++k){
            int lowd=32,at=-1;
            for(u32 v=a;v;){int i=take(v);int d=count1(b[i]&a);if(d<lowd)at=i,lowd=d;}
            a^=1u<<at;
            if(lowd<7)continue;
            u32 bc=b[at]&a,rc=r[at]&a;
            auto choose=[&](auto&& self,u32 bset,u32 left,int desired)->void{
                if(count1(bset)==desired){
                    u32 base=bset|1u<<at;
                    if(four(bset))return;
                    u32 rest=0;
                    // Every red neighbour has at most three red contacts
                    // inside the red block (a triangle-free (3,4)-graph).
                    // Its total red degree is at least seven.
                    for(u32 x=rc;x;){
                        int i=take(x);
                        if(count1(bset&r[i])>=3&&!tri(bset&r[i]))rest|=1u<<i;
                    }
                    ext(ext,0,base,0,rest,15-desired);return;
                }
                while(count1(bset)+count1(left)>=desired){
                    int i=take(left);
                    if(count1(b[i]&bset)<=3)self(self,bset|(1u<<i),left,desired);
                }
            };
            if(count1(rc)>=8)choose(choose,0,bc,7);
            if(count1(rc)>=7&&lowd>=8)choose(choose,0,bc,8);
        }
    }
};
struct Stats{
    u64 n=0,e[140]{},d[65]{},l[65]{},neq[140]{};
    u64 distribution[65][65]{};
    void add(const Rec&g,u32 mask){
        int blue=0,red=0;
        for(u32 v=mask;v;)blue+=count1(g.b[take(v)]&mask);
        for(u32 v=All^mask;v;)red+=count1(g.r[take(v)]&~mask);
        n++;e[g.edges]++;d[blue/2]++;l[red/2]++;
        // eA+eB >=17*8 + eBlueA16 + eBlueB16 in order 43 for h=8
        distribution[blue/2][red/2]++;
        neq[g.edges-blue/2]++;
    }
};
int main(int argc,char**argv){
    ifstream input("../upper/r45_24.g6");string s;
    while(getline(input,s))catalogue.push_back(s);
    int step=argc>1?atoi(argv[1]):100;int cpus=argc>2?atoi(argv[2]):4;
    vector<Stats> stats(cpus);
    vector<thread> pool;
    atomic<int> at{0};
    for(int t=0;t<cpus;t++)pool.emplace_back([&,t]{
        for(;;){
            int row=at.fetch_add(step);if(row>=int(catalogue.size()))break;
            Rec g(catalogue[row]);
            g.enumerate([&](u32 a){stats[t].add(g,a);});
            if(row%(50000*step)==0)cerr<<row<<" "<<seconds()<<endl;
        }
    });
    for(auto&t:pool)t.join();
    Stats out;
    for(auto &z:stats){
        out.n+=z.n;
        for(int i=0;i<140;i++){out.e[i]+=z.e[i];out.neq[i]+=z.neq[i];}
        for(int i=0;i<65;i++){out.d[i]+=z.d[i];out.l[i]+=z.l[i];}
    }
    cout<<"total "<<out.n<<" seconds "<<seconds()<<endl;
    for(auto &list:{make_pair(out.e,140),make_pair(out.neq,140),make_pair(out.d,65),make_pair(out.l,65)}){
        for(int i=0;i<list.second;i++)if(list.first[i])cout<<i<<":"<<list.first[i]<<" ";
        cout<<endl;
    }
}
