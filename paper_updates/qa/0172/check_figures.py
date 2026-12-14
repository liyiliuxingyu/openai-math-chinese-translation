from math import pi, cos, sin, tan, log, sqrt, fsum, atan2

def half_width(t):
    eta = 1 - abs(t)
    if eta == 0:
        return 0
    n = 2**14
    h = eta/n
    def regular(s):
        a = pi*s/4.
        return log(a/tan(a)) if a else 0.0
    s = regular(0.) + regular(eta) + fsum((4 if j&1 else 2)*regular(j*h) for j in range(1,n))
    return 2/pi*(eta*(1-log(pi*eta/4.))+h*s/3)

def boundary(s):
    return (8/pi**2)*sum((-1.)**j*complex(cos((2*j+1)*s),sin((2*j+1)*s))/(2*j+1)**2 for j in range(2**16))

def hull_area(points):
    p = sorted(points+[(-x,-y) for (x,y) in points], key=lambda xy:atan2(xy[1],xy[0]))
    return .5*fsum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1]))
for s in (0,pi/6,pi/4,-pi/6):
    assert abs(boundary(s)-complex(half_width(2*s/pi),2*s/pi))<1e-9
print('F(exp(i*pi/6))',boundary(pi/6),'lambda(1/3)',half_width(1/3))
a=half_width(.9)
b=[(1.,0.),(.5,sqrt(3)/2.),(-.5,sqrt(3)/2.)]
A=hull_area(b)
B=hull_area(b[:2])
print('lambda(0.9)',a,'lambda(0)',half_width(0))
print('vol(C)',A,'vol(Sigma)',B,'deficit',A-B,'rel. deficit',(A-B)/A)
assert a<(log(40/pi)+1)/(5*pi)<4/15 and half_width(0)>8/pi**2*(1-1/9)>32/45 and 2*a<half_width(0)
assert abs(A-B-sqrt(3)/2)<1e-14 and abs((A-B)/A-1/3)<1e-14
