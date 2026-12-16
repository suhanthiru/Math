#include "p17.hpp"
int main(){
    load();
    u64 total=0;int hi[18]{},lo[18]{},num[18]{},counts[24][18]{},links[24]{};
    map<string,set<u64>> masks;
    for(auto &f:fam){
        if(f.name.empty())continue;
        for(const auto &g:f.links){
            total++;int biggest=0,smallest=17;links[&f-fam]++;
            for(int i=0;i<7;i++){
                int h=count1(g.red[i]);biggest=max(biggest,h);smallest=min(smallest,h);num[h]++;
            }
            hi[biggest]++;lo[smallest]++;
            counts[&f-fam][biggest]++;
        }
    }
    cout<<"total "<<total<<endl;
    for(int i=10;i<=17;i++)cout<<i<<" "<<num[i]<<" "<<hi[i]<<" "<<lo[i]<<endl;
    for(int i=1;i<=23;i++){
        cout<<i<<" "<<links[i]<<" ";
        for(u32 w:fam[i].red)cout<<count1(w);
        for(int j=10;j<=17;j++)cout<<" "<<counts[i][j];cout<<endl;
    }
}
