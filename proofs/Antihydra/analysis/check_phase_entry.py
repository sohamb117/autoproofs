"""For an odd integer part, enter a branching interval in eleven steps."""
def verify():
    j=11
    a,b=3**j,2**j
    for k in range(b):
        # pull 2*m+[0,.95] back into [2*k+1,2*k+2].
        for m in range((a*(2*k+1)+2*b-1)//(2*b),(a*(2*k+2)*100-95*b)//(200*b)+1):
            for h in range(1,j+1):
                u,v=2**h,3**h
                z=(m*u+v//2)%v-v//2
                if not -95*v<=200*z<=95*(v-u):break
            else: break
        else: raise ArithmeticError(k)
    print('odd entry classes checked',b)

if __name__=='__main__':verify()
