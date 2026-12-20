"""Cross-check first-small-fibre counts, depth profiles and raw file integrity."""
import collections,hashlib,json,sys,struct
from pathlib import Path
root=Path.cwd()
def require(x):
    if not x: raise ValueError("failed consistency check")
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rows(file,tag):
    data=(root/file).read_text('utf-8-sig').splitlines()
    require(len(data)==(91 if tag=='row' else 90))
    require(data[-1].startswith('finished interval 0 89 count 23879184 elapsed ') if tag=='row' else data[-1]=='DONE 89')
    result={}
    for line in data:
        if not line.startswith(tag+' '):continue
        left,right=line.split(' |')
        h=left.split()
        i=int(h[1])
        require(i not in result)
        result[i]=(h,list(map(int,right.split())))
    require(set(result)==set(range(89)))
    return result
def check():
    p=rows('verified.log','row'); d=rows('direct.log','case')
    large=list(struct.unpack('<89Q',(root/'large.dat').read_bytes()))
    require((root/'small.dat').stat().st_size==8*23879184)
    ns=collections.Counter();proj=collections.Counter();direct=collections.Counter();tests=0
    for i in range(89):
        a,v=p[i];b,w=d[i]
        require(int(a[3])==large[i] and len(v)==38 and len(w)==56 and w[55]==0)
        first=[list(map(int,t.split(':'))) for t in a[8:]]
        other=[list(map(int,t.split(':'))) for t in b[2:]]
        require(len(other)==20)
        require([[t[0],t[2]] for t in first]+[[0,0]]*(20-len(first))==other)
        require(first[0][0]==23879184)
        for k,t in enumerate(first):
            for j,n in enumerate(t):ns[k,j]+=n
        proj.update(dict(enumerate(v)));direct.update(dict(enumerate(w)))
        tests+=int(a[7])
    result=dict(first=[[ns[k,j] for j in range(3)] for k in range(5)],seeds=sum(ns[k,2] for k in range(20)),terminal=tests,projected=[proj[j] for j in range(38)],direct=[direct[j] for j in range(56)],sha256={f:digest(root/f) for f in ['large.dat','small.dat','verified.log','direct.log']})
    print(result)
    (root/'counts.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':check()
