#pragma once
// Compile all admissible contact multisets into an automaton.
struct Machine{
    using Index=uint16_t;
    u8 letter[257]{};int stride=1;
    vector<Index> next;
    void init(vector<u32> &words){
        sort(words.begin(),words.end());assert(words[0]==0&&words.size()<65535);
        for(u32 w:words)if(w>0&&w<256)letter[w]=stride++;
        next.resize((words.size()+1)*stride);
        for(int i=1;i<int(words.size());i++){
            u32 w=words[i];
            for(int k=0;k<32 && (w>>k);k+=8){
                u32 pos=(w>>k)&255;assert(letter[pos]);
                u32 u=u32((u64(w)>>(k+8))<<k)|(w&u32(low(k)));
                int j=int(lower_bound(words.begin(),words.end(),u)-words.begin());
                assert(words[j]==u);next[(j+1)*stride+letter[pos]]=Index(i+1);
            }
        }
    }
    inline u32 go(u32 state,u32 projected)const{
        return next[state*stride+letter[projected+1]];
    }
};
struct Bundle{
    unordered_map<u32,Machine> machines;
    Bundle(const Table&t){
        unordered_map<u32,vector<u32>> data;
        for(u64 v:t.entries)data[u32(v>>32)].push_back(u32(v));
        for(auto &[key,value]:data)machines[key].init(value);
    }
};
struct Residual{
    u64 a=0,b=0,c=0;
    void set(int i,int n){
        assert(n>=0&&n<=7);if(n&1)a|=bit(i);
        if(n&2)b|=bit(i);if(n&4)c|=bit(i);
    }
    u64 allowed()const{return a|b|c;}
    Residual use(u64 flags)const{
        u64 m=flags&~a;
        return {a^flags,b^m,c^(m&~b)};
    }
};
