// Build a tiny catalogue of R(3,5,m) by one-vertex augmentation.
// Output one representative adjacency list per isomorphism class.
#include "base.hpp"
struct G{
    u32 r[13]{};
    int n=0;
    using Key=array<uint16_t,13>;
    Key canon(vector<u32> parts)const{
        for(size_t h=0;h<parts.size();h++){
            u32 X=parts[h];bool refine=false;
            vector<u32> result;
            for(u32 Y:parts){
                u32 rows[14]={};
                while(Y){
                    int a=take(Y);
                    rows[count1(r[a]&X)]|=1u<<a;
                }
                for(auto v:rows)if(v)result.push_back(v);
            }
            if(result.size()>parts.size()){
                parts=move(result);h=size_t(-1);
            }
        }
        if(int(parts.size())==n){
            Key k{};
            for(int i=0;i<n;i++){
                u32 v=r[countr_zero(parts[i])];
                for(int j=0;j<n;j++)if(v&parts[j])k[i]|=uint16_t(1<<j);
            }
            return k;
        }
        int b=100,j=-1;
        for(int i=0;i<int(parts.size());i++){
            int m=count1(parts[i]);if(m>1&&m<b)b=m,j=i;
        }
        Key best;best.fill(0xffff);
        for(u32 z=parts[j];z;){
            u32 x=1u<<take(z);
            vector<u32> q=parts;q[j]^=x;q.insert(q.begin()+j,x);
            best=min(best,canon(move(q)));
        }
        return best;
    }
    bool indep(u32 mask)const{
        while(mask) {int k=take(mask);if(r[k]&mask)return false;}
        return true;
    }
    void extend(map<Key,G>& unique)const{
        vector<u32> independents,quads;
        for(u32 i=0;i<bit(n);i++)if(count1(i)<=4 && indep(i)){
            independents.push_back(i);if(count1(i)==4)quads.push_back(i);
        }
        for(auto m:independents){
            bool hit=true;
            for(auto q:quads)if(!(m&q)){hit=false;break;}
            if(!hit)continue;
            G next=*this;next.n++;next.r[n]=m;
            for(u32 z=m;z;)next.r[take(z)]|=1u<<n;
            auto k=next.canon({(1u<<next.n)-1});unique.emplace(k,next);
        }
    }
};
int main(){
    vector<G> cur={G()};
    ofstream out("r35.txt");
    for(int n=1;n<=13;n++){
        map<G::Key,G> next;
        for(auto &g:cur)g.extend(next);
        cur.clear();
        for(auto &[k,v]:next){
            cur.push_back(v);out<<n;
            for(int i=0;i<n;i++)out<<" "<<k[i];out<<"\n";
        }
        cout<<n<<" "<<cur.size()<<" "<<seconds()<<endl;
    }
}
