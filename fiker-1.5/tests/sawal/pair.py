"""پرانا اور نیا fiker ایک ہی پروگراموں پر چلا کر لکھائی، HTML اور کوڈ ملاتا ہے۔ python3 -I pair.py <پرانا> <نیا> <پروگرام> <کام> [--hal]
--hal: ہر حکم والے سوال کے شروع میں «هلْ» لگا کر دیکھتا ہے کہ جواب وہی رہے۔"""
import sys,subprocess,re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
old,new,progs,work=map(lambda a:Path(a).resolve(),sys.argv[1:5]); hal='--hal' in sys.argv
def go(b,text,d,name):
    d.mkdir(parents=True,exist_ok=True); f=d/name; f.write_bytes(text)
    try: p=subprocess.run([str(b),name],cwd=d,capture_output=True,timeout=60)
    except subprocess.TimeoutExpired: return ('timeout',)
    h=d/(f.stem+'.output.html'); page=h.read_bytes() if h.exists() else b''
    f.unlink(); h.unlink(missing_ok=True)
    return p.returncode,p.stdout.decode('utf8','replace'),page.decode('utf8','replace'),p.stderr.decode('utf8','replace')
def norm(r):
    if len(r)<4: return r
    s=r[1].replace('هلْ ','')
    s=re.sub(r'ٹکڑا \d+','ٹکڑا',s)
    return r[0],s
def one(p):
    t=p.read_bytes()
    a=go(old,t,work/'a',p.name)
    if hal:
        # صرف وہ سطریں جن کا پرانا جواب ہاں/نہیں/معلوم نہیں/ابھی طے نہیں ہے اور «کیا …؟» ہے
        q={int(m) for m in re.findall(r'^سطر (\d+)، سوال: .*\n.*\n(?:.*\n)?  (?:کھلا مطلب: )?کیا ',a[1],re.M)} if len(a)==4 else set()
        L=t.decode('utf8','replace').split('\n')
        if not q or '\r' in ''.join(L) or max(q)>len(L): return p.name,'skip',0
        for i in q: L[i-1]='هلْ '+L[i-1].lstrip()
        b=go(new,'\n'.join(L).encode(),work/'b',p.name); same=norm(a)==norm(b); n=len(q)
    else:
        b=go(new,t,work/'b',p.name); same=a==b; n=1
    return p.name,'same' if same else 'differ',n
with ThreadPoolExecutor(4) as ex: R=list(ex.map(one,sorted(progs.glob('*.txt'))))
k={}
for n,s,c in R: k.setdefault(s,[]).append((n,c))
for s,v in k.items(): print(s,len(v),sum(c for _,c in v),*[n for n,_ in v[:15]] if s!='same' and s!='skip' else [])
