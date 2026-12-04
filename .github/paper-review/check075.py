from pathlib import Path
from hashlib import sha256
import json, re, sys
from collections import Counter
import fitz
from pypdf import PdfReader
from PIL import Image, ImageDraw
pdf, src, original, aux, enaux, log, output=map(Path,sys.argv[1:])
output.mkdir(parents=True,exist_ok=True)
def dump(name,data):
    (output/name).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
def groups(s):
    depth=0; buf=''; out=[]
    for c in s:
        if c=='{':
            if depth: buf+=c
            depth+=1
        elif c=='}':
            depth-=1
            if depth: buf+=c
            else: out.append(buf); buf=''
        elif depth: buf+=c
    return out
def extract(path):
    result={}; bib={}
    for s in path.read_text().splitlines():
        if s.startswith(r'\newlabel{'):
            key,record=groups(s)[0:2]
            if key.endswith('@cref'): continue
            fields=groups(record)
            result[key]={'number':fields[0],'tex_page':fields[1],'destination':fields[3]}
        elif s.startswith(r'\bibcite{'):
            key,val=groups(s)[0:2];bib[key]=val
    return result,bib
zh,bib=extract(aux);en,biben=extract(enaux)
reader=PdfReader(pdf); ereader=PdfReader(original); doc=fitz.open(pdf)
def dests(r):
    return {str(k):r.get_destination_page_number(v)+1 for k,v in r.named_destinations.items()}
zanchors=dests(reader);eanchors=dests(ereader)
lm={k:{'upstream':en.get(k),'chinese':v} for k,v in zh.items()}
for item in lm.values():
    for key,d in [('upstream',eanchors),('chinese',zanchors)]:
        ent=item[key]
        if ent: ent['physical_page']=d.get(ent['destination'])
differences={k:i for k,i in lm.items() if i['upstream'] is None or i['upstream']['number']!=i['chinese']['number'] or not i['upstream']['physical_page'] or not i['chinese']['physical_page']}
counts=Counter();unresolved=[]; info=[]; imgs=[]
for i,p in enumerate(doc):
    words=p.get_text('words'); outside=[list(w[:5]) for w in words if w[0]<-1 or w[1]<-1 or w[2]>p.rect.width+1 or w[3]>p.rect.height+1]
    page=reader.pages[i]
    for ann in page.get('/Annots',[]):
        an=ann.get_object()
        if an.get('/Subtype')!='/Link': continue
        act=an.get('/A',{}); d=an.get('/Dest',act.get('/D'))
        if act.get('/S')=='/URI': counts['external']+=1
        elif isinstance(d,str):
            counts['internal']+=1
            if d not in zanchors: unresolved.append([i+1,d])
        elif isinstance(d,list):
            counts['internal']+=1
        else: unresolved.append([i+1,str(an)])
    txt=p.get_text().strip()
    pix=p.get_pixmap(matrix=fitz.Matrix(1.3,1.3),alpha=False)
    im=Image.frombytes('RGB',(pix.width,pix.height),pix.samples)
    im.save(output/f'page-{i+1:02d}.jpg',quality=83,optimize=True)
    im.thumbnail((390,568));imgs.append(im)
    info.append({'page':i+1,'characters':len(txt),'words':len(words),'out_of_page_words':outside,'unresolved_placeholders':txt.count('??'),'distinct_pixels':len(im.resize((36,48)).getcolors(36*48) or [])})
for i in range(0,len(imgs),6):
    sub=imgs[i:i+6]; sheet=Image.new('RGB',(3*397,2*603),(218,221,225));dr=ImageDraw.Draw(sheet)
    for j,im in enumerate(sub):
        x=(j%3)*397+3;y=(j//3)*603+3
        sheet.paste(im,(x,y));dr.text((x+6,y+562),f'Page {i+j+1}',fill='black')
    sheet.save(output/f'sheet-{1+i//6:02d}.jpg',quality=85,optimize=True)
bb={}
for k,v in bib.items():
    bb[k]={'number':v,'upstream_number':biben.get(k),'chinese_page':zanchors.get('cite.'+k),'upstream_page':eanchors.get('cite.'+k)}
warn=[l for l in log.read_text().splitlines() if re.search(r'Overfull \\[hv]box|Missing character:|There were undefined|Rerun to get cross-references right|multiply defined|(?:Citation|Reference).*undefined',l)]
data={'source_pdf_sha256':digest(original),'source_pdf_pages':len(ereader.pages),'pdf_sha256':digest(pdf),'pages':len(reader.pages),'file_bytes':pdf.stat().st_size,'labels_verified':len(lm),'upstream_label_count':len(en),'source_only_labels':sorted(set(en)-set(zh)),'label_differences':differences,'bibliography':bb,'links':counts,'unresolved_internal_links':unresolved,'warnings':warn,'page_metrics':info,'upstream_files_sha256':{p.relative_to(src).as_posix():digest(p) for p in sorted(src.rglob('*')) if p.is_file()}}
dump('checks.json',data);dump('labels.json',lm)
print('PDF:',data['pdf_sha256'],'pages',data['pages'],'labels',len(lm),'differences',list(differences),'warnings',warn)
