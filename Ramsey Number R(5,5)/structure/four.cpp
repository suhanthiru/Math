// Independent checker of P with four arbitrary vertices rebuilt.
// Portable C++20. Build with optimization, assertions not needed.
#include <algorithm>
#include <bit>
#include <chrono>
#include <random>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using namespace std;
constexpr U bit(int i){return U(1)<<i;}
constexpr U universe = bit(43)-1;
int next_index(U& a){int i=countr_zero(a);a&=a-1;return i;}
void verify(bool good,const string &why){if(!good)throw runtime_error(why);}
U core,adj[2][43],maybe[2][43];
void init(){
    for(int x=0;x<43;x++)for(int d=1;d<=21;d++){
        int c=0;
        switch(d){
          case 1:case 2:case 3:case 9:case 11:case 12:case 13:case 15:case 18:case 20:c=1;break;
          case 5:c=-1;break;
        }
        int y=(x+d)%43;
        for(int k=0;k<=1;k++)if(k==c||c<0){
            maybe[k][x]|=bit(y);maybe[k][y]|=bit(x);
            if(k==c){adj[k][x]|=bit(y);adj[k][y]|=bit(x);}
        }
    }
}
// Exhaust all 123410 four-subsets, checking all images, not just shifts to a root.
set<U> canonical(){
    set<U> out;
    int count=0;
    for(int x=0;x<43;x++)for(int y=0;y<x;y++)
    for(int z=0;z<y;z++)for(int w=0;w<z;w++){
        U best=universe;
        for(int t=0;t<43;t++)for(int s:{1,-1}){
            auto image=[=](int j){return bit((43+t+s*j)%43);};
            best=min(best,image(x)|image(y)|image(z)|image(w));
        }
        count++;out.insert(best);
    }
    verify(count==123410 && out.size()==1540,"bad orbit count");
    return out;
}
struct Event {U vars;int c;};
using Formula=vector<Event>;
// List k-cliques in the union of the c graph with E5. In the fixed option
// we use only the c graph and output vertex masks for the row problem.
// In the cycle option output the E5 starts, retaining every occurrence.
void cliques(Formula& out,int k,int c,U candidates,bool fixed=false,U vertices=0){
    if(k==0){
        U h=vertices&((vertices>>5)|((vertices&31)<<38));
        out.push_back({fixed?vertices:h,c});
        return;
    }
    while(popcount(candidates)>=k){
        int x=next_index(candidates);
        const U neighbors=fixed?adj[c][x]:maybe[c][x];
        cliques(out,k-1,c,candidates&neighbors,fixed,vertices|bit(x));
    }
}
// Return existence for cycle constraints. With listing!=nullptr, enumerate
// every red support on the remaining row variables, even unconstrained ones.
// budget concerns fully matched events, each counted with multiplicity.
bool search(const Formula& f,U free,U red,U blue,int budget,vector<U>* listing){
    int weight[2][43]={},cost[2][43]={};
    U live=0,units=0;
    Formula next;
    next.reserve(f.size());
    for(auto e:f){
        if(e.vars&(e.c?blue:red))continue;
        U q=e.vars&free;
        if(!q){if(--budget<0)return false;continue;}
        next.push_back({q,e.c});live|=q;
        int n=popcount(q);
        if(n==1){units|=q;++cost[e.c][countr_zero(q)];}
        int h=1<<(2*(4-n)); // cycles on at most five vertices have <=4 edges
        while(q)weight[e.c][next_index(q)]+=h;
    }
    int slack=budget;
    for(U u=units;u;){
        int x=next_index(u);
        if((slack-=min(cost[0][x],cost[1][x]))<0)return false;
    }
    U r=0,b=0;
    for(U u=units;u;){
        int x=next_index(u),delta=cost[0][x]-cost[1][x];
        if(delta>slack)r|=bit(x);
        if(delta< -slack)b|=bit(x);
    }
    if(r|b)return search(next,free&~(r|b),red|r,blue|b,budget,listing);
    if(!live){
        if(listing)for(U a=free;;a=(a-1)&free){listing->push_back(red|a);if(!a)break;}
        return true;
    }
    long long best=-1; int selected=-1;
    while(live){
        int x=next_index(live);
        long long score=(weight[0][x]+2LL)*(weight[1][x]+2);
        if(score>best){best=score;selected=x;}
    }
    U branch=bit(selected);
    bool l=search(next,free^branch,red,blue|branch,budget,listing);
    if(l&&!listing)return true;
    bool h=search(next,free^branch,red|branch,blue,budget,listing);
    return l||h;
}
struct Row {U x[2]; Formula self;};
vector<Row> rows;
Formula active;
vector<vector<int>> pairColors;
int id[4],linkColor[4][4];
long long listed,singles,tests[4],ok[4],cases;
bool possible(int k){
    ++tests[k];
    if(search(active,universe,0,0,1,nullptr)){++ok[k];return true;}
    return false;
}
// All edges among new vertices now have known colours. In addition to the
// one-row and pair events, include multirow events only on monochromatic
// triples or quadruples, using common contact sets.
void append(int k){
    auto& row=rows[id[k]];
    active.insert(active.end(),row.self.begin(),row.self.end());
    for(int i=0;i<k;i++){
        int c=linkColor[i][k];
        U both=row.x[c]&rows[id[i]].x[c];
        cliques(active,3,c,both);
        for(int j=0;j<i;j++)if(linkColor[j][k]==c&&linkColor[j][i]==c){
            U triple=both&rows[id[j]].x[c];
            cliques(active,2,c,triple);
            if(j==1 && linkColor[0][k]==c && linkColor[0][i]==c && linkColor[0][j]==c)
                cliques(active,1,c,triple&rows[id[0]].x[c]);
        }
    }
}
void grow(int k){
    if(k==4)throw runtime_error("FOUND A COMPLETION");
    for(int i=id[k-1];i<int(rows.size());i++){
        id[k]=i;
        int forced_red=0,optional=0;bool bad=false;
        for(int a=0;a<k;a++){
            int mask=pairColors[id[a]][i];
            if(!mask){bad=true;break;}
            if(mask==2)forced_red|=1<<a;
            if(mask==3)optional|=1<<a;
        }
        if(bad)continue;
        for(int opt=optional;;opt=(opt-1)&optional){
            for(int a=0;a<k;a++)linkColor[a][k]=((forced_red|opt)>>a)&1;
            size_t size=active.size();
            append(k);
            if(possible(k))grow(k+1);
            active.resize(size);
            if(!opt)break;
        }
    }
}
// Pair prefilter with fixed triangles. Choose a centre and a second vertex
// in increasing order, then count larger common same-colour neighbours.
int triangle_cost(U mask,int c){
    int cnt=0;
    while(mask){
        int i=next_index(mask);
        U t=mask&adj[c][i];
        while(t){
            int j=next_index(t);
            if((cnt+=popcount(t&adj[c][j]))>=2)return 2;
        }
    }
    return cnt;
}
// Differential test of the weighted search against direct assignment scans.
int price(const Formula& events,U red){
    int n=0;
    for(auto e:events)if(!(e.vars&(e.c?~red:red)))n++;
    return n;
}
void test_search(){
    mt19937 rng(925311);
    for(int t=0;t<256;t++){
        U options=127;
        Formula f;
        int n=rng()%55;
        for(int i=0;i<n;i++){
            U set=0;int width=rng()%4+1;
            for(int j=0;j<width;j++)set|=bit(rng()%7);
            f.push_back({set,int(rng()&1)});
        }
        if(t%4==0)f.push_back({0,0});
        vector<U> brute,got;
        for(U x=0;x<=options;x++)if(price(f,x)<=1)brute.push_back(x);
        search(f,options,0,0,1,&got);
        sort(got.begin(),got.end());
        verify(got==brute,"small row test");
        verify(search(f,options,0,0,1,nullptr)==!brute.empty(),"small existence test");
    }
}
// Differential check of the event decomposition on two known P colourings.
// Compare after each newly inserted vertex, including the bare core.
void test_examples(U holes){
    U a=bit(4)|bit(18)|bit(23)|bit(28)|bit(42);
    U b=bit(4)|bit(18)|bit(23)|bit(37)|bit(42);
    U c=bit(0)|bit(3)|bit(5)|bit(18)|bit(23);
    U d=bit(0)|bit(5)|bit(18)|bit(20)|bit(23);
    auto before=active.size();
    for(int n:{18,19}){
        U m=holes,cycle=bit(n)-1;
        U x=n==18?a:c,y=n==18?b:d;
        auto check=[&](){
            int expected=(!(x&m))+(!(y&m));
            verify(price(active,cycle)==expected,"interval example projection");
        };
        check();
        int vertex[4]={};
        rows.clear();
        for(int k=0;k<4;k++){
            int v=next_index(m);
            vertex[k]=v;
            U r=adj[1][v];
            if(v<n)r|=bit(v+5);
            if(v>=5&&v-5<n)r|=bit(v-5);
            Row row{{core&~r,core&r},{}};
            for(int color=0;color<2;color++)cliques(row.self,4,color,row.x[color]);
            rows.push_back(row);id[k]=k;
            for(int i=0;i<k;i++)linkColor[i][k]=int((r>>vertex[i])&1);
            append(k);check();
        }
        rows.clear();active.resize(before);
    }
}
void trial(U holes,const vector<U>* expected){
    core=universe^holes;
    Formula fixed;
    active.clear();rows.clear();
    for(int c=0;c<2;c++){
        cliques(fixed,4,c,core,true);
        cliques(active,5,c,core);
    }
    test_examples(holes);
    vector<U> answers;
    search(fixed,core,0,0,1,&answers);
    sort(answers.begin(),answers.end());
    if(expected)verify(answers==*expected,"row mismatch "+to_string(holes));
    listed+=answers.size();
    size_t base=active.size();
    for(U red:answers){
        Row row{{core^red,red},{}};
        for(int c=0;c<2;c++)cliques(row.self,4,c,row.x[c]);
        active.insert(active.end(),row.self.begin(),row.self.end());
        if(possible(0))rows.push_back(row);
        active.resize(base);
    }
    int n=int(rows.size());
    singles+=n;
    pairColors.assign(n,vector<int>(n));
    for(int i=0;i<n;i++){
        id[0]=i;append(0);
        size_t prefix=active.size();
        for(int j=i;j<n;j++)for(int c=0;c<2;c++){
            if(triangle_cost(rows[i].x[c]&rows[j].x[c],c)>1)continue;
            id[1]=j;linkColor[0][1]=c;append(1);
            if(possible(1))pairColors[i][j]|=1<<c;
            active.resize(prefix);
        }
        active.resize(base);
    }
    for(int i=0;i<n;i++){
        id[0]=i;append(0);
        size_t prefix=active.size();
        for(int j=i;j<n;j++)for(int c=0;c<2;c++)if(pairColors[i][j]&(1<<c)){
            id[1]=j;linkColor[0][1]=c;append(1);
            grow(2);
            active.resize(prefix);
        }
        active.resize(base);
    }
    ++cases;
}
auto start=chrono::steady_clock::now();
void status(){
    cout<<"cases "<<cases<<" rows "<<listed<<" compatible "<<singles;
    for(int i=0;i<4;i++)cout<<" k"<<i+1<<" "<<ok[i]<<"/"<<tests[i];
    cout<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
int main(int argc,char**argv){
    try{
        init();test_search();auto todo=canonical();
        if(argc==3&&string(argv[1])=="--pilot"){
            int k=stoi(argv[2]);
            for(U x:todo){trial(x,nullptr);if(cases%100==0)status();if(cases>=k)break;}
            status();cout<<"Pilot only, no certificate comparison."<<endl;
            return 0;
        }
        verify(argc==2,"supply star.cert or --pilot count");
        ifstream in(argv[1]);
        verify(bool(in),"no certificate");
        string line;
        while(getline(in,line)){
            istringstream input(line);
            U holes;
            verify(bool(input>>holes)&&todo.erase(holes)==1,"invalid orbit");
            vector<U> answers;
            for(U v;input>>v;)answers.push_back(v);
            verify(input.eof(),"unparseable line");
            trial(holes,&answers);
            if(cases%100==0)status();
        }
        verify(in.eof()&&todo.empty(),"incomplete input");
        status();cout<<"All four-vertex replacements verified."<<endl;
    }catch(exception &e){cerr<<e.what()<<endl;return 1;}
}
