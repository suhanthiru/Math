#include "tree.hpp"
// The default covers the strongest statement, at order 43.
int main(int argc,char**argv){
    string prefix=argc>1?argv[1]:"min";
    int lim=argc>2?atoi(argv[2]):8191;
    int bound=argc>3?atoi(argv[3]):248;
    ofstream proof(prefix+".trees"),opened(prefix+".open"),missing(prefix+".other");
    assert(proof && opened && missing && bound>=248 && lim>0);
    int unresolved=0;
    load();cerr<<seconds()<<" loaded\n";
    Pool pool;
    map<pair<int,int>,int> decided;
    long long totalNodes=0;
    int wins=0,limit=0,accepted=0,largest=0;
    for(int t=1;t<=23;t++){
        auto &f=fam[t];
        u64 pairs=0,tri=0,closed=0,visited=0;
        int empty=0;
        vector<array<int,4>> red3;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if((f.red[i]>>j&1)&&(f.red[i]>>k&1)&&(f.red[j]>>k&1))
            red3.push_back({i,j,k,count1(f.red[i]&f.red[j]&f.red[k])});
        enumerate(t,[&](Instance c,const Link&A,const Link&B,const Perm&p){
            pairs++;
            for(auto [i,j,k,s]:red3){
                if(count1(A.cross(i,1)&A.cross(j,1)&A.cross(k,1))+
                   count1(B.cross(p[i],1)&B.cross(p[j],1)&B.cross(p[k],1))+s>4)return;
            }
            tri++;
            array<pair<int,int>,7> z;
            for(int i=0;i<7;i++){
                int m=6-f.deg[i];int n=m+count1(A.cross(i,1))+count1(B.cross(p[i],1));
                int score=(n>=23&&m>=2?200:0)+3*m+2*n;
                z[i]={-score,i};
            }
            sort(z.begin(),z.end());
            for(auto [neg,i]:z){
                int m=6-f.deg[i],n=m+count1(A.cross(i,1))+count1(B.cross(p[i],1));
                if(n<22||m<1)continue;
                int left=pool.get(A,i,0,t),right=pool.get(B,i,c.k,t);
                if(left>right)swap(left,right);
                auto key=make_pair(left,right);
                auto [it,fresh]=decided.emplace(key,0);
                if(fresh){
                    auto &a=pool.sides[left],&b=pool.sides[right];
                    Board board(a,b);auto cs=formula(board);
                    Search solver(board.x*board.y,cs,lim);
                    auto res=solver.run();
                    it->second=res;
                    visited+=solver.visited;
                    if(!res){
                        wins++;largest=max(largest,solver.visited);totalNodes+=solver.visited;
                        proof<<board<<" "<<solver.proof()<<"\n";
                    }else{
                        (res==1?accepted:limit)++;
                        missing<<res<<" "<<board<<"\n";
                    }
                }
                if(!it->second){closed++;return;}
            }
            if(++empty<1000000)opened<<c<<"\n";
        },bound);
        assert(pairs>=tri && tri==closed+empty);unresolved+=empty;
        cout<<t<<" pairs "<<pairs<<" tri "<<tri<<" closed "<<closed<<" open "<<empty<<" visited "<<visited<<" results "<<wins<<" "<<accepted<<" "<<limit<<" largest "<<largest<<" tree nodes "<<totalNodes<<" time "<<seconds()<<endl;
    }
    proof.close();opened.close();missing.close();
    if(!proof || !opened || !missing || unresolved) return 1;
    return 0;
}
