import json,fitz,hashlib,re,pathlib
root=pathlib.Path(__file__).parent
commits={'initial':'adc7f1241b42e322a6451854ab7e4b4c146bf78a','oct8':'301488868beec11bfd897168433b0a64f5258559','overview':'4eaee87548250b2682affda7d05d947c05554bae'}
out={'method':'Extract PDF URI annotations with PyMuPDF; deduplicate exact /blob/main/preprints/ paths; compare to fixed catalog. Line-wrap annotations are not counted multiple times.','versions':{}}
sets={}
for name,commit in commits.items():
 p=root/(name+'.pdf'); d=fitz.open(p); l=[a['uri'] for pg in d for a in pg.get_links() if a.get('uri')]; paths=sorted(set(x.split('/blob/main/')[1] for x in l if '/blob/main/preprints/' in x)); sets[name]=set(paths)
 out['versions'][name]={'commit':commit,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'pages':len(d),'URI_annotations':len(l),'unique_URIs':len(set(l)),'unique_preprint_paths':len(paths),'paths':paths}
c=set(json.load(open(root.parent/'OpenAI_math_scope_check.json'))['catalog_paths'])
out['current_vs_catalog']={'missing':sorted(c-sets['overview']),'extra':sorted(sets['overview']-c)}
def key(x):return re.sub(r'-(September|October)-\d+-2026$','',x.split('/')[1])
a={key(x):x for x in sets['initial']}; b={key(x):x for x in sets['oct8']}
out['initial_to_oct8']={'withdrawn':[a[k] for k in sorted(a.keys()-b.keys())],'added':[b[k] for k in sorted(b.keys()-a.keys())],'replaced_paths':[{'old':a[k],'new':b[k]} for k in sorted(a.keys()&b.keys()) if a[k]!=b[k]]}
out['oct8_to_current']={'removed':sorted(sets['oct8']-sets['overview']),'added':sorted(sets['overview']-sets['oct8'])}
out['scope_caution']='772 remains unexplained. Counts reconcile the versions, not user intent; do not silently exclude withdrawn papers or archived editions from all GitHub papers.'
(root/'result.json').write_text(json.dumps(out,ensure_ascii=False,indent=2))
print('withdrawn',len(out['initial_to_oct8']['withdrawn']),'replacements',len(out['initial_to_oct8']['replaced_paths']),'added current',len(out['oct8_to_current']['added']))
