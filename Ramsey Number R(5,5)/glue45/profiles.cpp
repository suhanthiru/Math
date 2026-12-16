#include "base.hpp"
constexpr u32 all=(1u<<17)-1;
u32 blue[17],red[17];bool b2[1<<17],b3[1<<17],r2[1<<17],r3[1<<17];
bool edge(const u32 *g,u32 m){while(m){int i=take(m);if(g[i]&m)return true;}return false;}
bool triangle(const u32 *g,u32 m){while(m){int i=take(m);if(edge(g,g[i]&m))return true;}return false;}
int main(){
    for(int i=0;i<17;i++){
        for(int j=1;j<=8;j++)blue[i]|=1u<<((i+j*j)%17);
        red[i]=all^blue[i]^(1u<<i);
    }
    vector<u32> bysize[9];
    for(u32 m=0;m<=all;m++){
        b2[m]=edge(blue,m);r2[m]=edge(red,m);b3[m]=triangle(blue,m);r3[m]=triangle(red,m);
        if(!b3[m])bysize[count1(m)].push_back(m);
    }
    for(int i=8;i>=0;i--){
        u64 counts[9][2]={};
        for(u32 s:bysize[i])for(int j=8;j>=0;j--)for(u32 t:bysize[j]){
            counts[j][0]+=!b2[s&t];
            counts[j][1]+=!r3[all^(s|t)];
        }
        cout<<i<<" "<<bysize[i].size()<<" avg compatibility ";
        for(int j=8;j>=0;j--)cout<<counts[j][0]/(double)bysize[i].size()<<"/"<<counts[j][1]/(double)bysize[i].size()<<" ";
        cout<<endl;
    }
}
