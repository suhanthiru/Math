#include "star.hpp"
int main(){
    for(auto &c:readC()){
        if(c.md!=2||c.e<16)continue;
        int n=0,a=0;
        for(int i=0;i<10;i++)if(c.d[i]==2){
            n++;for(int j=0;j<i;j++)if(c.d[j]==2)a+=c.adj(i,j);
        }
        cout<<c.number<<" "<<c.e<<" "<<n<<" "<<a;
        for(int i=0;i<10;i++)if(c.d[i]==2){
            string x;
            for(u32 s=c.r[i];s;)x+=char('0'+c.d[take(s)]);
            sort(x.begin(),x.end());cout<<" "<<x;
        }
        cout<<endl;
    }
}
