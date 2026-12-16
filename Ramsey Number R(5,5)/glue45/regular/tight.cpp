#include "star.hpp"
int main(int argc,char**argv){
    int choice=argc>1?atoi(argv[1]):85;
    ofstream out("ctable.txt");
    for(auto &c:readC()){
        Gram q(c);if(q.allgap()<0||!q.psd())continue;
        if(c.number==choice){
            cout<<c.number<<" "<<c.degrees()<<" "<<q.allgap()<<endl;
            for(int i=0;i<10;i++)cout<<i<<" "<<c.r[i]<<" "<<c.d[i]<<"\n";
        }
        vector<Probe> tight;
        auto test=[&](int d,const Probe& p){
            if(!d){
                tight.push_back(p);
                if(c.number==choice){
                    for(int i=0;i<10;i++)cout<<p.w[i]<<" ";cout<<"= "<<p.target<<"/11\n";
                }
            }
            return true;
        };
        q.shortvectors(18,test);
        int hist[11]={};int n=0;
        for(u32 z=0;z<1024;z++){
            bool ok=true;for(auto &p:tight){
                int v=p.dot(z);
                if(abs(11*v-p.target)>=11){ok=false;break;}
            }
            if(!ok)continue;
            hist[count1(z)]++;n++;
            if(c.number==choice&&n<=10)cout<<"row "<<z<<endl;
        }
        out<<c.number<<" "<<c.e<<" "<<tight.size()<<" "<<n;
        for(int v:hist)out<<" "<<v;out<<endl;
        if(c.number==choice)cout<<n<<" allowed"<<endl;
    }
}
