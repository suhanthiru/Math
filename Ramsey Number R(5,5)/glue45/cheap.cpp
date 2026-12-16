#include "base.hpp"
struct Stats{
    u64 count=0,tri=0,loc=0,near=0;
    u64 c[14]={},hist[14]={};
};
u64 maximal[14];
int main(){
    load();cerr<<seconds()<<" loaded\n";
    for(int t=1;t<=23;t++){
        Stats st;auto &f=fam[t];
        vector<array<int,4>> tr;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if((f.red[i]>>j&1)&&(f.red[i]>>k&1)&&(f.red[j]>>k&1)){
            tr.push_back({i,j,k,count1(f.red[i]&f.red[j]&f.red[k])});
        }
        enumerate(t,[&](Instance cx,const Link&a,const Link&b,const Perm&p){
            st.count++;
            for(auto [i,j,k,l]:tr)if(count1(a.cross(i,1)&a.cross(j,1)&a.cross(k,1))+
               count1(b.cross(p[i],1)&b.cross(p[j],1)&b.cross(p[k],1))+l>4)return;
            st.tri++;
            int mx=0,hist[14]={};
            bool ok=true;
            for(int i=1;i<7;i++)for(int j=0;j<i;j++){
                int c=f.red[i]>>j&1;
                u32 X=a.cross(i,c)&a.cross(j,c),Y=b.cross(p[i],c)&b.cross(p[j],c);
                int z=13-f.rem[pairid(i,j)]+count1(X)+count1(Y);hist[z]++;mx=max(mx,z);
                if(c && z>=9){
                    int x=count1(X),y=count1(Y),l=z-x-y;
                    int ex=0,ey=0;
                    for(u32 m=X;m;)ex+=count1(a.cross(take(m)+7,1)&X);
                    for(u32 m=Y;m;)ey+=count1(b.cross(take(m)+7,1)&Y);
                    if(max(ex,ey)>min(ex,ey)+4*l+(13-z)*max(x,y)+4*abs(x-y))ok=false;
                    if(z==13) {
                        u32 L=f.red[i]&f.red[j];
                        int lx=0,ly=0;
                        for(u32 m=L;m;){
                            int h=take(m);int q=count1(f.red[h]&L);
                            lx+=count1(a.cross(h,1)&X);
                            ly+=count1(b.cross(p[h],1)&Y);
                            if(q+count1(a.cross(h,1)&X)+count1(b.cross(p[h],1)&Y)!=4)ok=false;
                        }
                        if(4*x-ex-lx!=4*y-ey-ly)ok=false;
                    }
                }
            }
            st.c[mx]++;if(!ok)return;
            st.loc++;for(int i=0;i<=13;i++)st.hist[i]+=hist[i];
            maximal[mx]++;
        });
        if(st.count){
            cout<<t<<" "<<st.count<<" tri "<<st.tri<<" cuts "<<st.loc<<" mx";
            for(int i=8;i<=13;i++)cout<<" "<<st.c[i];
            cout<<" hist";for(int i=8;i<=13;i++)cout<<" "<<st.hist[i];cout<<" "<<seconds()<<endl;
        }
    }
    for(auto n:maximal)cout<<n<<" ";cout<<endl;
}
