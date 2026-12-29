"""Local integrity and scope check for the approved private release."""
from pathlib import Path,PurePosixPath
from hashlib import sha256
import io,stat,zipfile,itertools,xml.etree.ElementTree as ET
from figure import svg,caption
from ledger import compose
assert __debug__
prefix='MLWAS-2102.05831v3-'
def name(k,ext):return prefix+k+'-20261229.'+ext
def sha(b):return sha256(b).hexdigest()
def read(f):return Path(f).read_bytes()
def unpack(blob,totals):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        assert sum(i.file_size for i in z.infolist())<5000000 and z.testzip() is None
        assert len({n.casefold() for n in z.namelist()})==len(z.namelist())
        assert len({n.split('/')[0] for n in z.namelist()})==1
        for i in z.infolist():
            p=PurePosixPath(i.filename)
            assert not p.is_absolute() and '..' not in p.parts and str(p)==i.filename
            assert not stat.S_ISLNK(i.external_attr>>16) and chr(92) not in i.filename
        data={n.split('/',1)[1]:z.read(n) for n in z.namelist()}
        sums=data.pop('SHA256SUMS')
        assert sums==''.join(sha(v)+'  '+k+'\n' for k,v in sorted(data.items())).encode()
        totals[0]+=1
        totals[1]+=len(data)
        for k,v in data.items():
            if k.endswith('.zip'):unpack(v,totals)
        return data
def inputs():
    cap=name('Lean-private-caption','zip')
    integ=name('Lean-private-integrated','zip')
    b=read(cap)
    assert sha(b)=='032e0c84e5779bcd99d0282eeda7ab2d6ce284ae574d69bd5aa179a0d864a00a'
    counts=[0,0]
    c=unpack(b,counts)
    print('Checked',counts[0],'nested archives and',counts[1],'manifest entries including preserved duplicates')
    assert sha(c[integ])=='eb539fa7161e9e644c2b6dca46a88bfa1a44945a9f5f88c2aa045f6fd4ac087a'
    m=unpack(c[integ],[0,0])
    table={cap:b,integ:c[integ],name('caption-review','md'):c['REVIEW.md'],
        name('caption-audit','log'):c['audit.log'],name('caption-inventory','log'):c['inventory.log'],
        name('approved-crosswalk','md'):m['CROSSWALK.md'],name('integrated-audit','log'):m['audit.log']}
    seen=set()
    for k,h in [('caption','3f9c51e3f4ba657071a1fa35d7fb014ddcda62f738d28798ba7de9de3dd3dc49'),('integrated','0725a4ed470452be65911907894aa33a0d277cb256c4216bda77e492224080ea')]:
        r=read(name(k+'-receipts','sha256'))
        assert sha(r)==h
        for row in r.decode().splitlines():
            d,f=row.split('  ')
            assert d==sha(table[f])
            seen.add(f)
    assert seen==set(table)
    assert read('THEOREM5.md')==m['THEOREM5.md']
    for d,n,t,u in [(m,2447,2444,21995),(c,36,36,8520)]:
        log=d['audit.log'].decode()
        assert f'Checked {n} declarations, restricted to [propext, Classical.choice, Quot.sound]' in log
        assert f'Empty-kernel replay verified {t} project declarations with {u} total constants' in log
        assert log.splitlines()[-1].startswith('PASS elapsed=')
        assert '-DautoImplicit=false -DwarningAsError=true' in log
        for key,v in d.items():
            if key.endswith('.lean') and key!='FigureOne.lean':
                assert 'replaying '+key[:-5] in log
    assert m['checks.log'].endswith(b'PASS\n') and c['finite.log'].endswith(b'PASS\n')
    assert c['inventory.log'].endswith(b'PASS\n') and b'Graph files 1954 two-level 640 25 vertices 0' in c['inventory.log']
    print('Both receipts, approved math, runtime, prior audits and inventory authenticated')
    return m['CROSSWALK.md'].decode(),c['REVIEW.md'].decode()
def diagram():
    data=read('Figure1.svg')
    assert data==svg()
    xml=ET.fromstring(data)
    ns='{http://www.w3.org/2000/svg}'
    assert all(t.tag in {ns+s for s in ('svg','title','desc','rect','line','circle','g','text')} for t in xml.iter())
    text=[t.text for t in xml.findall(ns+'text')]
    assert text.count('Comparison solution')==2 and 'Optimal solution' not in text
    assert '9 + 48 = 57   >   12 + 40 = 52' in text
    assert ' '.join(text).endswith(caption.replace('\n',' '))
    assert xml.find(ns+'desc').text==caption.replace('\n',' ')
    allv=set(range(25))
    core={n for n in allv if 0<n//5<4 and 0<n%5<4}
    def delta(u,v):return abs(u//5-v//5),abs(u%5-v%5)
    grid={p for p in itertools.combinations(range(25),2) if sum(delta(*p))==1}
    inner={p for p in grid if set(p)<=core}
    top={p for p in itertools.combinations(range(25),2) if set(p)<=core and delta(*p)==(1,1)}|{(12,13)}
    expected=[top,grid,inner,grid,top,grid|top,inner,grid]
    groups=xml.findall(ns+'g')
    assert len(groups)==len(expected)
    for k,(g,want) in enumerate(zip(groups,expected)):
        x=(156,394,666,904)[k//2]
        y=418 if k%2 else 254
        coords={(x+35*(v%5-2),y+35*(v//5-2)):v for v in (allv if k%2 else core)}
        pts=[(int(p.get('cx')),int(p.get('cy'))) for p in g.findall(ns+'circle')]
        assert sorted(pts)==sorted(coords)
        segs=g.findall(ns+'line')
        edges=[tuple(sorted(coords[int(p.get('x'+j)),int(p.get('y'+j))] for j in '12')) for p in segs]
        assert sorted(edges)==sorted(want)
        red={e for e,p in zip(edges,segs) if p.get('stroke')=='#b74716'}
        assert red==(top-grid if k==5 else set())
    print('Eight drawings checked from coordinates. 9+48=57 > 12+40=52. Approved caption matches.')
def main():
    original,review=inputs()
    q='\n'.join('> '+s for s in caption.splitlines())
    assert q in review
    cur=read('CROSSWALK.md')
    assert cur==compose(original,review)
    assert q.encode() in cur
    for b in (cur,read('README.md')):
        for term in ['57 > 52','schematic','unreproduced','3,966','positive integer','Õ(n/√|S₁|)','2W','expected polynomial','Section 5']:
            assert term.encode() in b,term
        assert b'pending author approval' not in b
    diagram()
    print('PASS')
if __name__=='__main__':main()
