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

Contacts rename_row(Contacts a,const Labels &q,int n){
    Contacts r;r.fill(PALL);
    auto best=r;
    for(int t=0;t<136;t++){
        for(int j=0;j<n;j++)r[j]=P.rows[P.orbit[P.id[a[q[j]]]][t]];
        best=min(best,r);
    }
    return best;
}
int main(int argc,char **argv){
    if(argc<4)return 2;
    P.init();int n=atoi(argv[1]);auto g=Shape(n,atoi(argv[2]));string name=argv[3];
    Labels p=ID;
    do{if(g.word()==g.word(p))g.aut.push_back(p);}while(next_permutation(p.begin(),p.begin()+n));
    cout<<"word "<<g.word()<<" group "<<g.aut.size()<<endl;
    Search17 s(g,0,1000000000);s.visit(0);assert(!s.cut);
    int N=int(s.store.size());cout<<"rows "<<N<<endl;
    ofstream out(name+".masks");map<Contacts,int> ids;
    for(int i=0;i<N;i++){
        for(auto y:s.store[i])out<<y<<" ";out<<"\n";
        auto [pos,fresh]=ids.emplace(rename_row(s.store[i],ID,n),i);assert(fresh);
    }
    out.close();assert(out);
    if(argc<5)return 0;
    vector<vector<int>> action(g.aut.size(),vector<int>(N));
    for(int l=0;l<int(g.aut.size());l++)for(int i=0;i<N;i++)
        action[l][i]=ids.at(rename_row(s.store[i],g.aut[l],n));
    ifstream file(argv[4]);assert(file);int i,j;
    set<pair<int,int>> unique;
    ofstream todo(name+".todo");u64 read=0;
    while(file>>i>>j){
        read++;
        pair<int,int> a={i,j};
        for(auto &r:action){
            int x=r.at(i),y=r.at(j);if(x>y)swap(x,y);
            a=min(a,make_pair(x,y));
        }
        if(unique.insert(a).second)todo<<a.first<<" "<<a.second<<"\n";
    }
    todo.close();assert(file.eof()&&todo);
    cout<<"unresolved "<<read<<" unique "<<unique.size()<<" sec "<<seconds()<<endl;
}
