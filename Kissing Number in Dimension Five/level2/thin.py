"""Construct a new witness by rescaling each sector independently.
The thinning heuristic only proposes the weights. We test the full SDP separately.
"""
from edge import *
import argparse

def thin(xs,w,p):
    return np.concatenate([w[a:b]*p**k for k,(a,b) in enumerate(zip(offsets(xs),offsets(xs)[1:]),1)])
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('name')
    parser.add_argument('out')
    parser.add_argument('p',type=float)
    parser.add_argument('d',type=int)
    parser.add_argument('--floor',type=str,default='43')
    opt=parser.parse_args()
    xs,w=read(opt.name)
    v=thin(xs,w,opt.p)
    save(opt.out,xs,v)
    m=moment(xs,v,opt.d)
    a,b,mx=show(opt.out,m)
    print('N',Q.from_float(v[0]),float(v[0]))
    print('pivots',[[float(x) for x in pivots(H)] for H in matrices(m,opt.d)])
    if mx<opt.d or Q.from_float(v[0])<=Q(opt.floor):raise ArithmeticError('target failed')
    print('PASS edge matrices at degree',opt.d,'subject to separate PSD verification of the kernel blocks')
