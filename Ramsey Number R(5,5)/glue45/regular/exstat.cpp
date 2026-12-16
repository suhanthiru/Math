#include "star.hpp"
int main(){
    vector<Part> ds=readD();
    for(int e=15;e<=20;e++){
        // G minus three minima after complementing L. Rank by half penalty.
        int s=90-2*e;
        int t=55-2*(s%11); // not used
        int a=lower(s,11);
        int v[50]={};long long total=0;
        for(auto &d:ds)if(d.e==e+10){
            int p=(1100-20*d.e*2+d.sum2-a)/2;
            if(p<50)v[p]++;
            total++;
        }
        cout<<e<<" "<<total;
        for(int j=0;j<=12;j++)cout<<" "<<v[j];cout<<endl;
        for(int r=0;r<=3;r++){
            int u=4*10-2*e-2*r;if(u<0)continue;
            int q=4*r+9*u+16*(10-u-r);
            int gap=1010-2*e-q-2*a-lower(20+2*e,11);
            cout<<" r "<<r<<" gap "<<gap<<" max half "<<gap/4<<endl;
        }
    }
}
