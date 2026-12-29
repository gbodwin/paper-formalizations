"""Second-reader read-only checks. Run with Python 3 from a workspace containing rebuild/ and scratch/verify-124R/."""
import re, pathlib, hashlib, subprocess, tarfile, io, json, collections
if not __debug__: raise RuntimeError("Run without Python optimization")
P=pathlib.Path
project=P('rebuild')
v=P('scratch/verify-124R')
pin='cff0aa48146054323b89a4b281cbd436ccd7784d'
archive='Unlayered-2207.11832v2-124R.tar.gz'
receipt='Unlayered-2207.11832v2-124R-receipt.sha256'
def sha(d): return hashlib.sha256(d).hexdigest()
def entries(dat,base):
    result={}
    with tarfile.open(fileobj=io.BytesIO(dat),mode='r:gz') as f:
        for x in f:
            assert x.name.split('/')[0]==base and '..' not in x.name.split('/')
            if x.isdir():continue
            assert x.isfile()
            name=x.name.split('/',1)[1]
            assert name not in result
            result[name]=f.extractfile(x).read()
    return result
def manifest(dat,items):
    paths=[]
    for line in dat.decode().splitlines():
        h,k=line.split('  ',1)
        k=k.removeprefix('./')
        assert sha(items[k])==h,k
        paths.append(k)
    assert len(paths)==len(set(paths))
    return set(paths)
def git(*args):return subprocess.check_output(['git','-C',project,*args])
a=(v/archive).read_bytes()
r=(v/receipt).read_bytes()
assert sha(a)=='783c1f5e428605d259b66e8c5065bc4a7984e78d22c73e690e18e6923a7d16a4'
assert sha(r)=='1b64e60a2b7c052a8d0b801189d05182e4872f9b7f6ef96d150c8f4d836bfe29'
D=entries(a,'Unlayered-124R')
assert len(manifest(r,{archive:a,**{'Unlayered-124R/'+k:d for k,d in D.items()}}))==11
assert git('rev-parse','HEAD').decode().strip()==pin
files=set(git('ls-tree','-r','--name-only',pin).decode().splitlines())
assert set(D)==files==manifest(D['SHA256SUMS'],D)|{'SHA256SUMS'}
for f in files:
    assert D[f]==git('show',pin+':'+f)==(v/'Unlayered-124R'/f).read_bytes()==(project/f).read_bytes(),f
print(pin,len(files),'files all identical between pinned git blobs, project, tar, extraction')
print(sha(a),archive)
print(sha(r),receipt,'11 entries')
modules={k for k in files if k.startswith('Unlayered/') and k.endswith('.lean')}
src={'lake-manifest.json','lean-toolchain','lakefile.toml','verify.sh','Unlayered.lean','Audit.lean'}
assert manifest(D['evidence/source.sha256'],D)==modules|src
def txt(k): return D[k].decode()
hist='predecessor/Unlayered-2207.11832v2-'
assert sha(D[hist+'Lean124-receipts.sha256'])=='781f21b22887a13345eb469f57d63886e13b65dd8e8f918c4de0050aa9c71363'
histcheck={s.split()[1]:s.split()[0] for s in txt(hist+'Lean124-receipts.sha256').splitlines()}
for f in ['Lean115.tar.gz','source.sha256','review-115.md','site-index.html','Unlayered-2207.11832v2-Review.md','Unlayered-2207.11832v2-Audit124.md']:
    assert sha(D['predecessor/'+f]) in histcheck.values()
B=entries(D['predecessor/Lean115.tar.gz'],'final')
assert manifest(B['SHA256SUMS'],B)==set(B)-{'SHA256SUMS'}
assert B['evidence/source.sha256']==D['predecessor/source.sha256']
assert B['evidence/dependencies.tsv']==D['predecessor/dependencies.tsv']
base=manifest(B['evidence/source.sha256'],B)-src
assert len(base)==115 and base<modules and len(modules)==124
assert [k for k in base|src if D[k]!=B[k]]==['Unlayered.lean']
assert B['Unlayered.lean']==D['predecessor/Root115.txt']
mods=lambda names:{f[:-5].replace('/','.') for f in names}
assert set(re.findall('^import (.*)$',txt('Unlayered.lean'),re.M))==mods(modules)
print('115 predecessor modules preserved. Five non-root inputs preserved. New modules',sorted(mods(modules-base)))
log=txt('evidence/verify.log')
assert log.startswith('Confirmed absent .lake/build before verify.sh\n')
for p in json.loads(txt('lake-manifest.json'))['packages']: assert p['name']+' '+p['rev']+'\n' in log
expected=collections.Counter(mods(modules)|{'Unlayered'})
for pattern in [r'Built (Unlayered\S*) ',r'^replaying (Unlayered\S*)$']:
    assert collections.Counter(re.findall(pattern,log,re.M))==expected
assert log.endswith('replaying Unlayered with --fresh\nKernel replay completed\n')
print('Log matches all package revisions, all 125 builds, 125 ordinary replays, one --fresh aggregate')
rows=txt('evidence/dependencies.tsv').splitlines()
prior=B['evidence/dependencies.tsv'].decode().splitlines()
assert set(prior)<set(rows)
dep={n:(m,set(d)) for m,n,*d in (row.split('\t') for row in rows)}
assert len(dep)==len(rows)==2328
assert {m for m,d in dep.values()}==mods(modules)
assert all(d<=set(dep) for m,d in dep.values())
axrows=re.findall(r'^(Unlayered\.\w+)  (.+?)  \[(.*)\]$',log.replace(',\n ', ', '),re.M)
assert len(axrows)==len(set(n for m,n,axs in axrows))==1674
for m,n,axs in axrows:
    assert dep[n][0]==m and set(axs.split(', '))<={'','propext','Quot.sound','Classical.choice'}
assert 'Passed 2328 declarations including 1674 theorem declarations' in log
print(len(prior),'prior rows retained,',len(dep),'project declarations,',len(axrows),'theorems with allowed axiom reports')
ban={'Unlayered.Parameters','Unlayered.Forcing'}
bad={n for n,(m,_) in dep.items() if m in ban}
assert len(dep)-len(bad)==2240
assert not [(n,d&bad) for n,(m,d) in dep.items() if n not in bad and d&bad]
print('No incoming reference into the two reductions from 2240 other declarations')
for i in range(1,7):
    root='Unlayered.'+('' if i in (1,3) else 'RealBounds.')+'theorem'+str(i)
    reach={root}
    while True:
        extended=reach.union(*(dep[n][1] for n in reach))
        if extended==reach:break
        reach=extended
    included={dep[x][0] for x in reach}
    assert included <= mods(base)-ban
    if i not in (1,3): assert 'Unlayered.Round.Pruned.theorem'+str(i) in reach
    assert sorted(dep[n][0]+'\t'+n for n in reach)==sorted(txt('evidence/closure'+str(i)+'.txt').splitlines())
    print(root,len(reach),len(included))
old=re.findall(r'^\| (\w+) \| (\w+) \(\x60Unlayered/',txt(hist+'Audit124.md'),re.M)
new=[(k[10:-5],name) for k in modules-base for name in re.findall(r'^(?:private )?theorem (\w+)',txt(k),re.M)]
assert len(old)==len(set(old))==54 and len(new)==57 and set(old)<set(new)
assert set(new)-set(old)=={('Subdivision',n) for n in ('ends','adj','extend')}
for m,n in new:
    assert len([x for mo,x,_ in axrows if mo=='Unlayered.'+m and x.endswith('.'+n)])==1,(m,n)
    assert histcheck['checked/Unlayered/'+m+'.lean']!=sha(D['Unlayered/'+m+'.lean'])
print('All 54 documented names plus 3 helpers have printed axiom rows. All nine files differ from historical hash entries.')
for guide in ['index','additions']:
    text=txt('notes/'+guide+'.md')
    targets=re.findall(r'\[([^]]+)\]\(\.\./(Unlayered/\w+\.lean)#L(\d+)\)',text)
    for name,mod,i in targets:
        line=txt(mod).splitlines()[int(i)-1]
        assert re.search(r'(?<!\w)'+re.escape(name.split('.')[-1])+r'(?!\w)',line),(name,mod,i,line)
    print(len(targets),guide,'line targets matched')
    if guide=='additions':assert set(new)=={(m[10:-5],name) for name,m,_ in targets}
source=P('scratch/paper-v2.txt')
claims=re.findall(r'^\| ((?:Theorem|Definition|Proposition|Lemma) \d+) \| (\d+) \|',txt('notes/index.md'),re.M)
assert len(claims)==len(set(claims))==55
if source.exists():
    assert sha(source.read_bytes())=='0f270466734853c8c6239311c4af05fb436e46168358bd91414274a558c312d3'
    paper=source.read_text()
    print('Original reader text present. Checking page references.')
else:
    print('Reader text not present. Skipping the page-number check only.')
for name,page in claims if source.exists() else []:
    assert re.search('@P(?:'+page+'|[0-9]+-'+page+'): .*'+name+r'\b',paper),(name,page)
supp=txt('notes/claims.tsv').splitlines()[1:]
assert len(supp)==61
for r in supp:
    assert '| '+' | '.join(r.split('\t')[:2])+' |' in txt(hist+'Audit124.md'),r
print('55 distinct numbered entries and 61 inherited supporting headings checked')
out=P('scratch/independent-reader')
assert (out/'reader-deps.tsv').read_bytes()==D['evidence/dependencies.tsv']
bc=(out/'reader-axioms.tsv').read_text().splitlines()
assert len(bc)==len(dep)
fresh={n:(m,t,a) for m,n,t,a in [s.split('\t') for s in bc]}
assert fresh.keys()==dep.keys()
assert all(m==dep[n][0] and set(a.split(','))<={'','Classical.choice','propext','Quot.sound'} for n,(m,t,a) in fresh.items())
assert {(m,n,a) for n,(m,t,a) in fresh.items() if t=='true'}=={(m,n,','.join(sorted(a.split(', ')))) for m,n,a in axrows}
print('Independent Lean export agrees on all dependencies and printed theorem axiom sets.')
print('Axiom sets by declaration count:',collections.Counter(a for m,t,a in fresh.values()))
print('Independent export hashes:',sha((out/'reader-deps.tsv').read_bytes()),sha((out/'reader-axioms.tsv').read_bytes()))
skipped='Unlayered.Stretch.ball._unsafe_rec'
assert (out/'replay-scope.log').read_text().splitlines()==[
    f'Filtered by kernel replay {skipped} unsafe=false partial=true theorem=false',
    '2328 local constants, 1 filtered by unsafe or partial status']
assert fresh[skipped][1]=='false' and not any(skipped in txt(f'evidence/closure{i}.txt') for i in range(1,7))
assert {n for n,(_,refs) in dep.items() if skipped in refs}=={skipped}
print('Replay scope filter omits one isolated partial implementation auxiliary. All theorem declarations pass the filter.')
for f,amount in [('numbered',55),('supporting',61),('additions',57)]:
    data=(out/(f+'.tsv')).read_text().splitlines()
    assert len(data)==1+amount and all(len(row.split('\t'))==5 for row in data)
    print(f,'review register rows:',amount)
