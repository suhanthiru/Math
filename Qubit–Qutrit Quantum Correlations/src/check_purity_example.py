"""Arithmetic for the purity example in manuscript/purity.tex."""
from check_triangle_examples import example,Q
def main():
    B=[[17,2,-1],[2,15,2],[-1,2,16]]
    D=[Q(-3),Q(1),Q(2)]
    a,b,c=example(B,D,(16,24,96,96,40))
    assert Q(sum(x*x for t in B for x in t),48**2)==Q(197,576)<Q(11,32)
if __name__=='__main__':main()
