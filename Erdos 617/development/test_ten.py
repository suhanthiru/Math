for b in (10,11):
    for i in range(b+1):
        for j in range(11):
            for k in range(11):
                if 10*i+b*(j+k)>6*b:
                    continue
                x,y,z=b-i,10-j,10-k
                A,B,C=x*y-b-10,x*z-b-10,y*z-20
                if (min(A,B,C)>0 and A*B>20*x*x and
                        A*C>(b+10)*y*y and B*C>(b+10)*z*z):
                    continue
                if i+j+k!=6 or max(i,j,k)!=6 or (b==11 and i):
                    raise ArithmeticError(b,i,j,k)

