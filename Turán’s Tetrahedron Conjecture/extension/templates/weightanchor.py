from propagate import *
s0=(79,497,497)
def rotate(x):return reindex(x,(1,2,0),(1,2,0))
OUT={s0,tuple(map(rotate,s0)),tuple(rotate(rotate(x)) for x in s0)}
def test():
    for st in sorted(OUT):
        C=Counter()
        for order,sig,sub,to in choose4(st,1):
            w=tuple(map(pop,to))
            if sum(w)+w[2]<=20:continue
            C['raw']+=1
            if any(sum(map(pop,t))>=17 and t not in OUT for t in sub.values()):continue
            C['live']+=1
            if C['live']<=4:print('survives',st,order,sig,sub,to,w)
        print(st,C)
if __name__=='__main__':test()
