#include "p17.hpp"
struct Image{
    int r,z;string word;
};
bool maximum(u32 q){
    for(u32 v=PALL^q;v;v&=v-1)if(!P.b3[q|(v&-v)])return false;
    return true;
}

using Combo=array<int,3>;
int main(){
    P.init();
    vector<int> rows;for(int i=0;i<NROWS;i++)rows.push_back(i);
    auto ok=[](int i,int j){return (P.ok[1][i][j/64]>>(j%64))&1;};
    auto canonical=[](Combo c,bool sort){
        for(int i=0;i<136;i++){
            Combo q={P.orbit[c[0]][i],P.orbit[c[1]][i],P.orbit[c[2]][i]};
            if(sort)std::sort(q.begin(),q.end());
            if(q<c)return false;
        }
        return true;
    };
    map<array<int,4>,int> freq,freqraw;
    ofstream out("all_triangles.txt");int n=0,h=0;
    for(int i:rows)if(P.primary[i])for(int j:rows)if(ok(i,j)){
        for(int v=0;v<W;v++)for(u64 bits=P.ok[1][i][v]&P.ok[1][j][v];bits;){
            int k=64*v+take(bits);
            u32 a=P.rows[i],b=P.rows[j],c=P.rows[k];
            u32 t=PALL^(a|b|c);if(P.r2[t])continue;
            auto ac=Combo{i,j,k};
            if(!canonical(ac,false))continue;
            auto types=array<int,4>{count1(a),count1(b),count1(c),count1(t)};
            n++;freqraw[types]++;
            bool minimal=canonical(ac,true);
            if(minimal){freq[types]++;h++;}
            out<<a<<" "<<b<<" "<<c<<" "<<t<<" "<<minimal<<"\n";
        }
    }
    cout<<n<<" total, unordered "<<h<<endl;
    for(auto &[c,v]:freqraw)cout<<c[0]<<c[1]<<c[2]<<" common "<<c[3]<<" ordered "<<v<<" unordered "<<freq[c]<<endl;
}
