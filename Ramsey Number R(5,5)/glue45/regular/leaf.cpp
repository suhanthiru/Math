#include "window.hpp"
using namespace std;
Part c;
u32 first8[8]={};
struct Seed{
    int id;
    u32 own[3]; // connections to the 8-vertex block
    int ext[3]; // H adjacency
    int w; // w-neighbours in H
};
bool maps_to8(const Part& d,u32 subset,int cpoint,int i,int *order){
    if(i==8)return true;
    int a=i+1;
    for(u32 z=subset;z;){
        int v=take(z);bool ok=true;
        if(cpoint!=-1 && d.adj(v,cpoint)!=c.adj(a,9))continue;
        for(int j=0;j<i;j++)if(c.adj(a,j+1)!=d.adj(v,order[j])){ok=false;break;}
        if(ok){order[i]=v;if(maps_to8(d,subset^(1u<<v),cpoint,i+1,order))return true;}
    }
    return false;
}
int main(){
    c=readC()[85];auto ds=readD();
    map<tuple<int,int,int,int,int,int>,int> freq;
    u64 hits[10]={};Window root,z1,z2;
    for(auto &d:ds){
        if(d.e!=26||d.md<3||d.xd>6)continue;
        hits[0]++;Gram g(d);if(g.allgap()<0)continue;hits[1]++;
        if(!root.root(d))continue;
        hits[2]++;
        for(u32 t=0;t<2048;t++)if(count1(t)==8){
            bool cubic=true;
            for(u32 x=t;x;){int j=take(x);if(count1(d.r[j]&t)!=3){cubic=false;break;}}
            if(!cubic)continue;
            hits[3]++;int order[11];
            if(!maps_to8(d,t,-1,0,order))continue;
            hits[4]++;
            if(!root.feasible(t,1,&z1))continue;
            hits[5]++;
            u32 h=2047^t;
            for(u32 x=h;x;){
                int missing=take(x);
                for(u32 triple=t;triple;triple=(triple-1)&t)if(count1(triple)==3&&!d.edge(triple)){
                    u32 w=(h^(1u<<missing))|triple;
                    if(d.tri(w)||!z1.feasible(w|2048,3,&z2))continue;
                    hits[6]++;
                    int y[3],e=d.edge(h)?(d.tri(h)?3:0):0;
                    int b=0;
                    for(u32 a=h;a;){
                        int j=take(a);
                        e+=count1(d.r[j]&a);
                        y[b++]=100*int(j!=missing)+10*count1(d.r[j]&h)+count1(d.r[j]&t);
                    }
                    sort(y,y+3);freq[{e,y[0],y[1],y[2],0,0}]++;
                }
            }
        }
    }
    for(int i=0;i<7;i++)cout<<i<<" "<<hits[i]<<endl;
    for(auto [p,n]:freq){
        auto [e,x,y,z,u,v]=p;
        cout<<e<<" "<<x<<" "<<y<<" "<<z<<" "<<n<<endl;
    }
    cout<<seconds()<<endl;
}
