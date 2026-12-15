"""Recompute the finite traversal, bounds and printed table comparison using exact rationals."""
from pathlib import Path
root=Path(__file__).resolve().parents[2]
if not __debug__:
 raise RuntimeError("Enable assertions")
from itertools import product
import csv,json,re
from fractions import Fraction as Q
import math
d=(root/"original/0216/verification/data")
r=json.loads((d/"parameters.json").read_text())
order=r['array_order']; data=r['arrays']
rows=list(csv.DictReader((d/"parameter-assignments.tsv").read_text().splitlines(),delimiter='\t'))
def parse(f):
 z=re.findall(r'\\begin\{verbatim\}(.*?)\\end\{verbatim\}',f.read_text('utf8'),re.S)
 return {k:[int(t) for t in block.split()] for k,block in zip(order,z,strict=True)}
for f in ((root/"original/0216/build/sections/parameter-tables.tex"),(root/"translated/0216/sections/parameter-tables.tex")):
 assert parse(f)==data
 print(f.relative_to(root).as_posix(),'exact',sum(map(len,data.values())))
def shapes(n):
 return [t for t in product(range(n+1),repeat=3) if sum(t)==n]
S=shapes(16); A=[g for g in S if g==tuple(sorted(g))]; G=[g for g in A if min(g)>0]
B=[t for t in shapes(8) if min(t)>0];Z=[t for t in shapes(8) if min(t)==0]
assert list(map(len,[A,G,B,Z]))==[30,21,21,24]
idx={k:0 for k in order}; checks=[]
def add(k,parent='-',col='-',pair='-',im=False):
 j=idx[k]
 if not im:idx[k]+=1
 checks.append([k,'-' if im else str(j),str(parent),str(col),str(pair),'0' if im else str(data[k][j]),str(im).lower()])
for j in range(17):add('a',col=j)
for a,ps in [('P',G),('p',B)]:
 for s in ps:
  l=sum(s)//2
  for i,k in enumerate(s):
   for j in range(max(0,k-l),k//2+1):add(a,s,i,j,j==k//2)
for t in B:
 for u in shapes(4):
  if max(u)==2 and all(a<=b for a,b in zip(u,t)):add('d',t,u)
weights=[0,1,2,2,3,4]
for t in Z:
 pairs=[(i,j) for i in range(6) for j in range(i,6) if weights[i]+weights[j]==max(t)]
 for q in pairs:add('z',t,pair=q,im=q==pairs[-1])
for j,(a,b) in enumerate(zip(checks,rows,strict=True)):
 assert a==list(b.values()),(j,a,b)
print('checked TSV traversal',len(checks),'explicit',idx,'implicit',len(checks)-sum(idx.values()))
alln={0}|{n for k in 'aPpz' for n in data[k]}
assert (len(alln),min(alln),max(alln))==(223,-120770,45052)
def F(n):return sum(Q(n,640000)**j/math.factorial(j) for j in range(17))**64
assert all(Q(1,2**23)<F(n)<2**23 for n in alln)
tau=2*Q(1,3**63)/(63*(1-Q(1,9)));eps=2048*tau
assert tau<Q('3.120348e-32') and eps<Q('6.391e-29') and (Q(68,3)+9*Q('2.371056')+8)*eps<Q('3.324e-27')
print('exact weight arguments',len(alln),'exact error bounds checked')

def parse_tab(f):
 txt=f.read_text('utf8')
 blocks=re.findall(r'\\begin\{tabular\}.*?\\hline(.*?)\\end\{tabular\}',txt,re.S)
 rows=[]
 for block in blocks:
  for ln in block.splitlines():
   bits=re.findall(r'&\s*(\d*\.\d{9})',ln)
   if bits:rows.append([Q(n) for n in bits])
 assert len(rows)==12 and all(len(v)==3 for v in rows)
 return rows
p=(root/"original/0216/build/sections/parameters.tex")
m=parse_tab(p)
print('source decimals in printed tables',sum(map(len,m)))
z=(root/"translated/0216/sections/parameters.tex")
assert parse_tab(z)==m
print('translated decimals checked')
def P(y):
 z=(y-1)/(y+1)
 return 2*sum(z**(2*j+1)/(2*j+1) for j in range(31))
ln7_upper=2*P(Q(2))+P(Q(7,4))+3*tau
Omega=Q('2.371056')
H,Bstar,T=m[10]
Sstar=sum(m[11])
Cstar=Bstar+sum(map(sum,m[:10]))/3
bound=(12+Omega)*Q('4e-8')
assert bound==Q('5.7484224e-7')
margin=H+Cstar+Omega*Sstar/3-8*ln7_upper-bound
assert margin>Q('4.1011e-6')
print('rounded comparison lower bound > 0.0000041011, floor scaled by 1e20 is',int(margin*10**20))

import hashlib,sys
for mode,log in [('rational','rational_series_with_tail_enclosure'),('native','native')]:
 ref=json.loads(Path(__file__).with_name(mode+'.json').read_bytes())
 result=json.loads((Path(sys.argv[1])/(mode+'.json')).read_bytes()) if len(sys.argv)>1 else ref
 assert result['parameter_sha256']==hashlib.sha256((d/'parameters.json').read_bytes()).hexdigest()
 assert (result['mode'],result['dps'],result['mpmath_version'],result['log_mode'])==('interval',80,'1.3.0',log)
 assert len(result['checks'])==13 and all(v is True for v in result['checks'].values())
 for k in ('checks','exact_structure_checks','counts'):
  assert result[k]==ref[k], k
 print(mode, '13/13 checks')
