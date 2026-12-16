#include "local.hpp"
int main(int argc,char**argv){
    int cpus=argc>1?atoi(argv[1]):4;
    int sample=argc>2?atoi(argv[2]):1000;
    int budget=argc>3?atoi(argv[3]):1023;
    int first=argc>4?atoi(argv[4]):1;
    int last=argc>5?atoi(argv[5]):511;
    string prefix=argc>6?argv[6]:"";
    int bound=argc>7?atoi(argv[7]):242;
    readentries();
    auto groups=read_table();mutex lock;Trials total;
    cout<<"id total tested cases SAT cutoff open nodes biggest sides sample time\n";
    vector<ofstream> proof(cpus),gaps(cpus);
    for(int t=0;t<cpus;t++)if(!prefix.empty()){
        proof[t].open(prefix+to_string(t)+".trees");gaps[t].open(prefix+to_string(t)+".open");
        assert(proof[t]&&gaps[t]);
    }
    atomic<int> errors{0};
    process(groups,cpus,[&](int i,u32 w,const vector<Mark> &v,int t){
        Summary s(i,w,v,bound);u64 raw=0;
        Pilot a(s,budget);
        minstd_rand rnd(i);
        s.enumerate([&](int x,int p,int y,u64 bits){
            raw+=count1(bits);
            while(bits){
                int j=y+take(bits);
                if(sample<=1||rnd()%sample==0){
                    if(!a.decide(x,j,p,proof[t])&&gaps[t])
                        gaps[t]<<i<<" "<<x<<" "<<j<<" "<<p<<"\n";
                }
            }
        });
        if(!prefix.empty()){
            proof[t].flush();gaps[t].flush();if(!proof[t]||!gaps[t])errors++;
        }
        lock_guard<mutex> g(lock);
        auto &r=a.stats;total+=r;
        cout<<i<<" "<<raw<<" "<<r.hits<<" "<<r.solved<<" "<<r.sat<<" "<<r.limit<<" "<<r.open<<" "<<r.nodes<<" "<<r.maxnodes<<" "<<a.h.sides.size()<<" "<<sample<<" "<<seconds()<<endl;
    },first,last);
    auto &s=total;
    cerr<<"total "<<s.hits<<" solved "<<s.solved<<" sat "<<s.sat<<" cut "<<s.limit<<" nodes "<<s.nodes<<" open "<<s.open<<" time "<<seconds()<<endl;
    for(int m=1;m<8;m++)for(int n=20;n<=24;n++)if(s.reasons[m][n])cerr<<m<<" "<<n<<" "<<s.reasons[m][n]<<endl;
    if(errors||s.open)return 1;
}
