#include "window.hpp"
int main(int argc,char**argv){
    int step=argc>1?atoi(argv[1]):80;
    auto C=readC();auto D=readD();
    struct Row{
        u64 n=0,a[5]{},mx[5]{},had[5]{},valid=0,scl=0,try2=0,ok=0,ok2=0,total=0;
    };
    Row table[31];Options v;
    for(auto &d:D)if(d.number%step==0&&d.e>=25&&d.e<=30){
        Gram b(d);if(b.allgap()<0||!v.setup(d))continue;
        auto &s=table[d.e];s.n++;
        for(int i=1;i<=4;i++){
            u64 r=v.choices[i].size();s.had[i]+=r>0;s.mx[i]=max(s.mx[i],r);s.a[i]+=r;
        }
        for(auto &c:C)if(c.e==d.e-10&&Gram(c).allgap()>=0&&v.has(c)){s.valid++;s.scl+=v.choices[c.md].size();}
        if(d.number%(step*50))continue;
        for(int j=1;j<=4;j++){
            auto&r=v.choices[j];
            for(auto x:r){
                Window w;bool ok=v.root.feasible(x,j,&w);assert(ok);
                for(int i=j;i<=4;i++)for(u32 y:v.choices[i]){
                    s.total++;
                    if(!v.test.re[x&y]){s.try2++;if(w.feasible(y|2048,i-1))s.ok++;}
                    if(!v.test.nt[2047^(x|y)]&&w.feasible(y,i))s.ok2++;
                }
            }
        }
    }
    for(int i=25;i<=30;i++){
        auto &s=table[i];
        cout<<i<<" "<<s.n;
        for(int j=1;j<=4;j++)cout<<" "<<s.had[j]<<":"<<s.a[j]/double(s.n)<<":"<<s.mx[j];
        cout<<" valid "<<s.valid<<" first "<<s.scl<<" pairs "<<s.total<<" red "<<s.try2<<" -> "<<s.ok<<" blue "<<s.ok2<<endl;
    }
    cout<<seconds()<<endl;
}
