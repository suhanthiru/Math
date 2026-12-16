from guidepins import *
from functools import reduce
def find(prior='chain2',target=6322248,opt=76391):
    a=lite();Z=np.load('tmp/'+prior+'.npy')
    X,A,B,idx=extra(a)
    a.cache='tmp/short_V7p_corner_12_48_11.npz';a.variant=0;a.tag='T8'
    H=Full.hint(a)
    P=a.P;z0=P[opt]
    lengths=np.bitwise_count(A^X[target])*2
    slack=lengths-np.bitwise_count(B^z0).sum(1).astype(int)
    tight=np.flatnonzero(slack==0)
    print('tight',len(tight),np.bincount(lengths[tight]),slack.min())
    print('hit',H[target],Z[target],'diff real',np.count_nonzero((H>=0)&(H!=Z)))
    for f in ['chain1','ff1','ff1_best','full_T8_32_2531_0_18_2_0_1','full_T8_32_4053_0_21_3_0_1','full_T8_32_7267_0_17_2_0_1']:
        if not Path('tmp/'+f+'.npy').is_file():continue
        U=np.load('tmp/'+f+'.npy')
        print(f,'hit',U[target],'real diff',np.count_nonzero((H>=0)&(H!=U)))
    mask=X^X[target]
    OX=P[Z]^z0;other=B^z0
    bound=[set(),set()]
    union=np.zeros(len(mask),bool);big=np.zeros(len(mask),bool)
    for j in tight:
        w=mask[idx[j]];r=~other[j]
        i=np.flatnonzero(mask&~w==0)
        union[i]=True
        bad=i[np.any(OX[i]&r,axis=1)]
        if not len(bad):continue
        big[bad]=True
        slot=np.bitwise_or.reduce(OX[bad]&r,axis=0)
        for branch in [0,1]:bound[branch].update([64*branch+i for i in range(64) if int(slot[branch])>>i&1])
    print('all',len(X),'faces',union.sum(),'violating',big.sum(),'slots',sorted(set.union(*bound)))
    V=np.flatnonzero(big)
    np.savez('tmp/'+prior+'forcedfaces.npz',V=V,union=union)
if __name__=='__main__':find()
