from guidepins import *
from compress import packZ
dc=ct.CDLL(str(Path("tmp/constrain.dll").resolve()))
def one(a,idx,B,tag,duration=240):
    with np.load('tmp/cx_'+tag+'.npz') as t:
        Y=t['Y'];E=t['E'];P=t['P'];sel=t['sel'].tolist();c=t['cls'][idx]
    labs=packZ(B,sel)
    assert np.array_equal(labs[:9],P)
    u,g=np.unique(labs,return_inverse=True);g=g.astype(np.int32)
    print('start',tag,len(c),'sources',len(u),'groups',len(Y),len(E),flush=True)
    if len(Y)*len(u)>460000000:return
    D=np.empty((len(u),len(Y)),np.uint8)
    rc=dc.project(len(Y),len(E),ptr(E),len(c),len(u),ptr(c),ptr(g),ptr(D),duration)
    if rc:print('timeout',rc,flush=True);return
    violation=np.bitwise_count(labs^u[:,None]).astype(int)-D[:,c]
    if violation.max()>0:
        i,j=np.unravel_index(violation.argmax(),violation.shape)
        print('forced failure',tag,int(violation.max()),int((violation>0).sum()),i,j,flush=True);return
    cnt=np.zeros(len(Y),np.int16)
    for i,p in enumerate(u):
        f=np.bitwise_count(Y^p)
        cnt+=f>D[i]
    print('survives',tag,'violators',np.count_nonzero(cnt),'max',cnt.max(),flush=True)
    np.savez('tmp/cd_'+tag+'.npz',D=D,U=u)
def run(prior='chain2',*ids):
    a=lite();_,A,B,idx=extra(a)
    for i in ids:one(a,idx,B,prior+'_'+str(i))
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
