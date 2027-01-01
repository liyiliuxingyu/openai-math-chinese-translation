import fitz, re, collections, unicodedata as u
import sys
if not __debug__ or len(sys.argv) != 3:
 raise SystemExit("python check-english.py <upstream.pdf> <rebuilt.pdf> (without -O)")
a,b=map(fitz.open,sys.argv[1:])
def links(d):
 l=[]
 for pg in d:
  for v in pg.get_links():
   dest=v.get('nameddest',v.get('uri',''))
   dest=re.sub(r'^(?:proposition|lemma|definition|corollary|notation|example)\.','theorem.',dest)
   l.append((v['kind'],dest))
 return l
x,y=links(a),links(b)
print(len(x),len(y),x==y,collections.Counter(x)-collections.Counter(y),collections.Counter(y)-collections.Counter(x))

def stream(d):
 seq=[]
 fonts=set()
 for i,p in enumerate(d):
  t=[(v['font'],ch[1],ch[0])for v in p.get_texttrace()for ch in v['chars']if ch[1]>=0]
  def tstr(t):return ''.join(chr(c) for f,g,c in t)
  if i:
   head='ThecanonicalLanglandsgroupanditslocalmaps'+str(i+1)
   assert tstr(t).startswith(head),tstr(t)[:50]
   t=t[len(head):]
  else:
   assert tstr(t)[-1]=='1'
   t=t[:-1]
  seq.extend(t)
 st=tstr(seq)
 q=st.index('Contents1Introduction')
 r=st.index('PartIOneisomorphism',q)
 assert all(l['page'] < len(d) and l['page']>=0 for p in d for l in p.get_links() if l['kind']==4)
 titles=[(h,t,page)for h,t,page in d.get_toc()if h==1 or (h==2 and re.match(r'^\d+ ',t))]
 print('toc',titles[:3],titles[-2:])
 words=''.join(u.normalize("NFKC",d[3].get_text()).split()).split("Contents1Introduction",1)[1]
 words='1Introduction'+words
 for h,t,page in titles:
  if t in ("Contents", "References"): continue
  item=''.join(u.normalize('NFKC',t).split())+str(page)
  assert words.startswith(item),(item,words[:64])
  words=words[len(item):]
 assert not words,words
 return [[(f,g)for f,g,c in s] for s in [seq[:q],seq[q:r],seq[r:]]]
s,t=stream(a),stream(b)
assert x==y and [(z[0],z[1])for z in a.get_toc()]==[(z[0],z[1])for z in b.get_toc()]
assert s[0]==t[0] and s[2]==t[2]
print('body glyphs',len(s[0])+len(s[2]))
