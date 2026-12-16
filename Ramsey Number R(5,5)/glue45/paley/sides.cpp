#include "p17.hpp"
struct Image{
    int r,z;string word;
};
bool maximum(u32 q){
    for(u32 v=PALL^q;v;v&=v-1)if(!P.b3[q|(v&-v)])return false;
    return true;
}
int main(){
    P.init();int buckets[9]{},single[9]{};
    vector<int> m;for(int i=0;i<NROWS;i++)if(maximum(P.rows[i])){
        int j=count1(P.rows[i]);buckets[j]++;single[j]+=P.primary[i];m.push_back(i);
    }
    for(int i=0;i<9;i++)if(buckets[i])cout<<i<<" "<<buckets[i]<<" "<<single[i]<<endl;
    for(int flag=0;flag<=1;flag++){
        map<array<int,3>,int> count;int n=0,f=0;
        ofstream out(flag?"pairs.txt":"allpairs.txt");
        for(int i=0;i<NROWS;i++)if(P.primary[i]&&(!flag||maximum(P.rows[i]))){
            for(int j=0;j<NROWS;j++)if(!flag||maximum(P.rows[j])){
                u32 x=P.rows[i],y=P.rows[j],t=PALL^(x|y);if(P.r3[t])continue;
                bool ok=true;
                for(int a=0;a<136;a++)if(P.orbit[i][a]==i&&P.orbit[j][a]<j){ok=false;break;}
                if(!ok)continue;
                n++;f+=i<=j;
                count[{count1(x),count1(y),count1(t)}]++;
                out<<x<<" "<<y<<" "<<count1(t)<<endl;
            }
        }
        cout<<"flag "<<flag<<" n "<<n<<" weak half "<<f<<endl;
        for(auto &[s,k]:count)if(s[0]>=s[1])cout<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<k<<"\n";
    }
}
