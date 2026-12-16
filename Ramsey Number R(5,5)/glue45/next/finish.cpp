#include "local.hpp"
// Try all remaining red neighbourhoods for the unresolved alignments,
// without any lower cut on their order or shared order.
int main(int argc,char**argv){
    const string path=argc>1?argv[1]:"residue.txt";
    const string target=argc>2?argv[2]:"extra.trees";
    ifstream in(path);ofstream out(target);assert(in&&out);
    readentries();auto groups=read_table();int i,x,y,p;
    set<string> lines;
    while(in>>i>>x>>y>>p){
        auto &[w,v]=*next(groups.begin(),i-1);Summary s(i,w,v);Half8 h(s);
        bool found=false;
        for(int z=7;z>=0;z--){
            Board b=h.board(h.key(x,y,p,z));
            auto cs=formula(b);Search solver(b.x*b.y,cs,1000000);
            if(solver.run()==0){
                ostringstream line;line<<b<<" "<<solver.proof();
                lines.insert(line.str());
                cout<<i<<" "<<x<<" "<<y<<" "<<p<<" root "<<z<<" m "<<b.m<<" order "<<b.x+b.y+b.m<<" nodes "<<solver.visited<<endl;
                found=true;break;
            }
        }
        if(!found){cerr<<"remaining unresolved\n";return 1;}
    }
    for(const auto &s:lines)out<<s<<"\n";
    out.close();assert(out);
    cerr<<"extra trees "<<lines.size()<<endl;
}
