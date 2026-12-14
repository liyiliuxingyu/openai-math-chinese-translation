from fractions import Fraction as F
from math import comb

def parts(n):
    k=1 if n==4 else 2
    b=F(1,2) if n==4 else F(2,3)
    w=F(3,14) if n==4 else F(1,3) if n<7 else F(1,2)
    c=F(121,35) if n==4 else F(n*n+5*n+7,(n+1)*(n+3))
    return k,b,w,c

def polynomial(n,z):
    k,b,w,c=parts(n)
    e=(z**(-n)-1)/n
    W=z**k-z**(k-1)+e
    G=b*(z**k-1+k*e)
    I=k*k*((z**(2*k-1)-1)/(2*k-1)-F(2,n+1-k)*(1-z**(k-1-n))+(1-z**(-2*n-1))/(2*n+1))
    D=z**k-1-G
    L=c*(((n-1)*b*b*z*I-2*n*G*G)/(w*(2*n+8))+D*D/(1-w))
    return z**(2*n)*(2*W-L)

def big(n):
    c=parts(n)[-1]
    H=18*(n+4)/c
    A4=F(2*n-8,3)
    A2=H-12*n-32-F(64,n)
    A1=-H+F(16*(n-1),3)+32-F(16*(n-1),2*n+1)
    A0=-H/n+6*n+40+F(64,n)-F(128,n*n)
    B2=16+F(64,n)
    B0=H/n-48-F(64,n)+F(256,n*n)
    T0=F(16*(n-1),2*n+1)-F(128,n*n)
    return {2*n+4:A4,2*n+2:A2,2*n+1:A1,2*n:A0,n+2:B2,n:B0,0:T0}

def shifted(terms):
    return [sum(a*comb(i,j) for i,a in terms.items()) for j in range(max(terms)+1)]

def go():
    small={
      4: (2880,{10:462,9:-983,8:93,5:3399,4:-3378,0:407},[1728,-1446,-6711,1173,17052,20796],11943),
      5: (712800,{14:151525,12:-273570,11:-680800,10:938157,7:225720,5:-462264,0:101232},[623700,-1505900,-5802775,12849430,86314305,191506920],207280425),
      6: (221130,{16:48399,14:-75894,13:-218004,12:285961,8:56940,6:-127478,0:30076},[452790,679380,-132249,7800780,51269452,146058120],114414300)}
    bounds={
      7:([-2,-11,60,-2,50],[F(5,26),F(1233,1144),F(589,176)],F(119,11),829),
      8:([-1,-6,72,-6,46],[F(37,28),F(10707,3640),F(1153,208)],F(210,13),1146),
      9:([-1,-6,72,-6,46],[F(101,136),F(3851,2040),F(395,112)],F(66,5),1290)}
    for n in range(4,31):
        k,b,w,c=parts(n)
        left=c*(2*n*b*b/(w*(2*n+8))-(1-b)**2/(1-w))
        assert left<=F(2*k-1,k*k)
        if n<=6:
            assert left==[F(11,12),F(589,864),F(1387,1890)][n-4]
            scale,t,row,at8=small[n]
            a=shifted(t)
            assert a[:8]==[0,0]+row and min(a[8:])>=0
            assert sum(k*comb(i,8) for i,k in t.items() if i==max(t) or k<0)==at8
        else:
            scale=9*(n+4)/c
            t=big(n)
            a=shifted(t)
            assert a[:2]==[0,0] and a[2]==scale*(n+3-8*c) and min(a[2:])>0
            q=shifted({i-2*n:a for i,a in t.items() if i>=2*n})
            r=shifted({i-n:a for i,a in t.items() if n<=i<2*n})
            if n<=9:
                vals,row,at5,at2n1=bounds[n]
                assert all(a>=b for a,b in zip(q[:3]+r[:2],vals))
                u,v,w,y,z=vals
                parent=lambda j:v+w*F(j-1,2*n-j+2)
                val=lambda j:u+F(y,2**j)+F(j,2*n-j+1)*parent(j)+(z*F(comb(n,j-1),comb(2*n,j)) if j<5 else 0)
                assert [val(j) for j in range(3,6)]==row
                assert parent(5)==at5 and v+2*n*w==at2n1
            else:
                assert q[0]+r[0]/8>0 and q[1]>0
        for z in map(F,range(2,2*n+7)):
            assert scale*polynomial(n,z)==sum(a*z**i for i,a in t.items())
    assert [4*a*b-d*d for a,b,d in [(400,1400,1446),(1000,17052,8111),(200000,2900000,1505900),(230000,86314305,8702775)]]==[149084,2419679,52265190000,3670867899375]
    assert 4*452790*51269452-132249**2==92839690886319
    print('Exact rational cross-check of selected coefficients and polynomial evaluations in sec. 04, dimensions 4 to 30, passed.')
if __name__=='__main__':go()
