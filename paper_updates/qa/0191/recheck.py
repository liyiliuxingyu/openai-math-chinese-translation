"""第191篇的独立有理区间复算。仅核对明列的数值比较和表格，不认证解析论证。

在英文或中文 LaTeX 源码目录下执行此脚本，也可将该目录作为参数传入。
所有输入常数由分数或十进制字符串构成。内部只用整数及有理运算。
"""
from fractions import Fraction as Q
from math import isqrt, comb, factorial
from pathlib import Path
import re
import sys

DIR = (Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd()) / 'sections'
checks = []
failures = []


def check(label, truth):
    checks.append(label)
    if not truth:
        failures.append(label)


def table(name, label, cols, expected_count):
    text = (DIR / (name + '.tex')).read_text(encoding='utf-8')
    tag = r'\label{' + label + '}'
    if text.count(tag) != 1:
        raise ValueError(label)
    body = text.split(tag)[0].rsplit(r'\begin{tabular}', 1)[1].split(r'\end{tabular}')[0]
    rows = []
    for line in body.splitlines():
        if '&' not in line or not re.match(r'^[$\[\s]*[.0-9]', line):
            continue
        items = re.findall(r'[-+]?(?:\d+/\d+|\d+(?:\.\d*)?|\.\d+)', line)
        if len(items) != cols:
            raise ValueError(line)
        rows.append([Q(x) for x in items])
    if len(rows) != expected_count:
        raise ValueError(f'{label}: {len(rows)}')
    return rows


def root(x):
    D = 10**35
    r = isqrt(int(x * D**2))
    lo, hi = Q(r, D), Q(r+1, D)
    if not (0 <= lo and lo*lo <= x <= hi*hi):
        raise ArithmeticError(x)
    return lo, hi


def alt(a, b):
    # arctan(1/a) 在两个相邻交错部分和之间
    return sum(Q((-1)**j, (2*j+1)*a**(2*j+1)) for j in range(b+1))


pi_lo, pi_hi = Q('3.14159'), Q('3.14160')
check('cert:pi', pi_lo < 16*alt(5,7)-4*alt(239,6)
      < 16*alt(5,6)-4*alt(239,7) < pi_hi)
sqrt_lo = root(2*pi_lo)[0]
sqrt_hi = root(2*pi_hi)[1]


def negexp(t):
    if t < 0:
        raise ValueError(t)
    return [sum((-t)**j / factorial(j) for j in range(n+1)) for n in (15, 14)]


def normal(x):
    # 返回标准正态密度、分布函数各自的下、上界
    a,b = negexp(x*x/2)
    l,u = [sum((-1)**j * abs(x)**(2*j+1)/(2**j*factorial(j)*(2*j+1))
               for j in range(n+1)) for n in (15, 14)]
    if min(a,l) < 0:
        raise ArithmeticError(x)
    c,d = Q(1,2) + l/sqrt_hi, Q(1,2) + u/sqrt_lo
    return (a/sqrt_hi, b/sqrt_lo, c, d) if x >= 0 else (a/sqrt_hi, b/sqrt_lo, 1-d, 1-c)


x,y = Q('.6119'), Q('.6121')
a,b,c,d = normal(-x)
e,f,g,h = normal(-y)
check('cert:Df-left', Q('-.000131') < 2*x-b/c <= 2*x-a/d < Q('-.000126'))
check('cert:Df-right', Q('.000120') < 2*y-f/g <= 2*y-e/h < Q('.000124'))
check('cert:Df-interval', Q('-.000430') < 2*x-b/g <= 2*y-e/d < Q('.000424'))
x = Q('.612')
check('cert:f', Q(9,4)*normal(-x)[2]/negexp(x*x)[1] > Q('.884383832'))
check('cert:f-min', Q('.884383832')*(1-Q(1,10**7)) > Q('.8843837'))


def cap(x):
    t = 1-x*x
    l,u = root(t)
    z = sum(Q(comb(2*j,j),4**j*(2*j+1))*x**(2*j+1) for j in range(5))
    p = Q(1,2)-(z+x**11/(11*t)+x*u)/pi_lo
    P = Q(1,2)-(z+x*l)/pi_hi
    return p, P, 6*x*p-2*t*u/pi_lo, 6*x*P-2*t*l/pi_hi


x,y = Q('.29'), Q('.294')
p,P,l,u = cap(x)
check('cert:F-left', Q('-.0047010') < l <= u < Q('-.0046981'))
check('cert:R', Q(9,4)*p/(1-x*x)**3 > Q('.9312526'))
p,P,l,u = cap(y)
check('cert:F-right', Q('.0007683') < l <= u < Q('.0007712'))
check('cert:H', p-y/pi_lo > Q('.22198'))
check('cert:R-prime', Q(9,4)*Q('.004702')/(1-y*y)**4 < Q('.015189') < Q('.03'))
check('cert:R-min', Q('.9312526')-Q('.03')*(y-x) == Q('.9311326'))

quantiles = table('certificates', 'cert:quantiles', 4, 9)
bounds = table('scalars', 'sc:interval-table', 4, 10)
for i,(a,q,gap,U) in enumerate(quantiles,1):
    l,u,L,H = normal(q)
    check(f'quantile[{i}]', L > 0 and 10**6*((Q('.415')+Q('.15')*a)*a-H) > gap)
    check(f'G[{i}]', q < 0 and 0 < u*(q*L+u)/L**2 < U)
    check(f'G-vs-U[{i}]', a == bounds[i][0] and U < bounds[i][2])
check('sc:cover', bounds[0][0]==0 and bounds[0][2]==1 and bounds[-1][1]==Q(2,3)
      and all(bounds[j][1]==bounds[j+1][0] for j in range(9)))
for i,(a,b,U,delta) in enumerate(bounds,1):
    low = Q(9,8)/pi_hi/(1+root(1-a*a)[1])-U*(Q('.415')+Q('.15')*b)**2
    check(f'Delta[{i}]', a < b and low*10**6 > delta > 0)
check('sc:P0', (Q('.415')+Q('.15')*Q(2,3))*Q(2,3)==Q(103,300)<Q(1,2))

q0 = Q('.066')
J = Q('.415')
penalty = 8*(3/pi_lo)**2*q0*q0
check('elim:third-radius', (J/Q('.23')-Q('.734'))/9-Q('.116')==Q(101,34500))
c = Q('.44')**2
check('elim:large-third', (c-q0*q0)*(c-2*q0*q0)-penalty > Q('.00321132'))
small = table('elimination', 'elim:small-table', 4, 4)
check('elim:cover', small[0][0]==Q('.23') and small[-1][1]==Q('.44')
      and all(small[j][1]==small[j+1][0] for j in range(3)))
for i,(a,b,m,gap) in enumerate(small,1):
    M = 1-Q('.116')/(J/b-Q('.734'))-b*b-2*q0*q0
    check(f'M[{i}]', a < b and J/b > Q('.734') and M > m > 0)
    check(f'small[{i}]', (a*a-q0*q0)*M-penalty > gap > 0)

four = table('elimination', 'elim:four-table', 4, 2)
final = table('elimination', 'elim:final-table', 4, 2)
for i,(A,m,emin,gap) in enumerate(four):
    d,k = A-Q('.15'), m-3
    s = J/d
    K = d*Q('.42')/(s+Q('.42'))
    def E(x): return J*x-d*x*x
    assert_A, exact, flower, tgap = final[i]
    l,u = root(Q(1,5))
    check(f'parameters[{i}]', assert_A==A==[Q('.929'),Q('.884')][i] and m==5+i)
    check(f'e06[{i}]', E(q0)==Q(['.023996676','.024192696'][i]))
    check(f'e5[{i}]', J*l-d/5 > emin > E(q0))
    check(f'four[{i}]', K*(4*s*s-1+(m-4)*q0*q0)+(m-4)*E(q0)-(1-A)>gap>0)
    check(f'cap-budget[{i}]', k*E(Q('.42'))-(1-A)==Q(['.0027688','.0184672'][i]))
    l,u = root(J*J-4*d*(1-A)/k)
    tlo,thi = (J-u)/(2*d),(J-l)/(2*d)
    check(f't0[{i}]', Q(['.1070554','.1176565'][i])<tlo<=thi<Q(['.1070555','.1176566'][i]))
    check(f'final-exact[{i}]', E(Q('.23'))+k*E(q0)-(1-A)==exact>0)
    check(f'final-F[{i}]', J*root(Q('2.6')*q0)[0]-Q('2.6')*d*q0+k*E(q0)-(1-A)>flower>0)
    check(f'final-s[{i}]', s*s-Q('2.6')*thi>tgap>0)
check('elim:end', Q('1.5')*(Q('2.6')-Q('.12'))**2-10*(3/pi_lo)**2 > Q('.10667806'))
print(f'checked={len(checks)}, failed={len(failures)}')
if failures:
    print(*failures,sep='\n')
    raise SystemExit(1)
