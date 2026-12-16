#include "../base.hpp"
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
    bool edge(u32 mask)const{return !indep(mask);}
    bool allowed(u32 mask)const{
        for(u32 x=mask;x;){
            int v=take(x);
            if(count1(r[v]&mask)>2||edge(r[v]&x))return false;
            for(u32 j=x&r[v];j;){
                if(count1(r[v]&r[take(j)])>=2)return false;
            }
        }
        return true;
    }
    void extend(map<Key,G>& unique,set<array<int,3>>& profiles,bool last)const{
        vector<u32> quads;
        for(u32 i=0;i<bit(n);i++)if(count1(i)==4 && indep(i))quads.push_back(i);
        for(u32 m=0;m<bit(n);m++){
            int d=count1(m);if(d>n)continue;
            bool hit=true;
            for(int i=0;i<n;i++)if(count1(r[i])+int((m>>i)&1)<d){hit=false;break;}
            if(!hit||!allowed(m))continue;
            for(auto a:quads)if(!(m&a)){hit=false;break;}
            if(!hit)continue;
            G next=*this;next.n++;next.r[n]=m;
            for(u32 z=m;z;)next.r[take(z)]|=1u<<n;
            if(!last&&!unique.emplace(next.canon({(1u<<next.n)-1}),next).second)continue;
            array<int,3> p{};
            for(int k=0;k<=n;k++){
                for(u32 y=next.r[k]&u32(low(k));y;){
                    int j=take(y);int t=count1(next.r[j]&next.r[k]);assert(t<=2);p[t]++;
                }
            }
            profiles.insert(p);
        }
    }
};
int main(){
    vector<G> cur={G()};
    ofstream f("profiles.txt");f<<"0 0 0 0\n";
    for(int n=1;n<=11;n++){
        map<G::Key,G> next;set<array<int,3>> p;
        for(auto &g:cur)g.extend(next,p,n==11);
        cur.clear();
        for(auto &[k,v]:next)cur.push_back(v);
        for(auto a:p)f<<n<<" "<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
        f.flush();cout<<n<<" "<<cur.size()<<" "<<p.size()<<" "<<seconds()<<endl;
    }
}
