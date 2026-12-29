"""Independent mechanical checks of the pinned PDF, index and examples.
These checks complement the proof audit. They do not interpret theorems.
"""
from pathlib import Path
import hashlib, re, subprocess, sys

paper = Path(__file__).resolve().parents[1]
pdf = Path(sys.argv[1])
digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
assert digest == "740f8a77d4e72d2fd1b5c2eb99fcdb45d1d449f7edad779e0365b3f42ab72437"
pages = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"],text=True).split("\f")
if not pages[-1].strip():
    pages.pop()
assert len(pages) == 38
expected = {
    "1": [1,1,2,4,4],
    "4": [8,9,9,11,11,12,12],
    "5": [14,14,14,15],
    "6": [16,16,16,16,16,17,17,19,20],
    "7": [21,21,22,22,22,22,22,22,23,23,25,26,26,26,27,27,28,29,29,29],
    "A": [31,33,34,34,35,36,36,36,37,37],
}
anchors = {f"{k}.{i}":page for k,group in expected.items() for i,page in enumerate(group,1)}
found = set()
for i, page in enumerate(pages,1):
    for m in re.finditer(r"^\s*(Definition|Claim|Theorem|Lemma)\s+([A\d]\.\d+)\b",page,re.M):
        key = m[2]
        assert key in anchors,(key,i)
        if i == anchors[key]:
            found.add(key)
assert set(anchors) == found, set(anchors)-found
inventory = (paper/"INVENTORY.md").read_text()
rows = [x.split("|")[1:3] for x in inventory.splitlines() if x.startswith("| ") and x[2].isdigit()]
for key, page in anchors.items():
    matched = []
    for page_text,label in rows:
        if key not in re.findall(r"\b[A\d]\.\d+\b",label):
            continue
        for token in page_text.split(","):
            p = [int(n) for n in token.split("–")]
            if p[0] <= page <= p[-1]:
                matched.append(label)
    assert matched,(key,page)
print("PDF",digest,len(pages),"pages,",len(found),"numbered items located")
# Claim 4.6, p.12. Direct enumeration without the Lean code.
a,r=64,8
def critical(x,y):
    u,v,w = 1,1,1
    path=[(False,u,v,w)]
    while u+x<=a and v+y<=a and w+x*x+y*y<=a*r:
        path.extend([(True,u+x,v,w+x*x),(False,u+x,v+y,w+x*x+y*y)])
        u,v,w=u+x,v+y,w+x*x+y*y
    assert 4*r*(len(path)-1)>=a
    return path
paths=[critical(4,y) for y in range(4,9)]
assert len({tuple(p[:2]) for p in paths})==1
assert len({tuple(p) for p in paths})>r//2
assert len(paths[0])-1==30>2*a//r
print("pp. 12 and 15, lengths at the shared arc", [len(p)-1 for p in paths])
# Claims 6.1 and 6.3. Closed intervals, including their right endpoints.
c,r=2,256
h=r//(16*c**3)
gap=r//(2*c)-h
assert h==2 and gap==62<64
print("p. 16, actual gap",gap,"claimed",r//(2*c))
# A.4(3), paginated one-based interval and residue class.
nu=2
matching=[k for k in range(1,nu*nu+1) if nu<k<=2*nu and (k-2)%nu==0]
assert matching==[4] and matching[0]>nu
print("p. 34, second row and second column meet at",matching[0])
# P. 32 box height and the p. 33 translation with integral parameters.
c=1024
a=100*32**3
f=a//(100*32**3)
assert f*(c//2)**2>a//32
print("pp. 32–33, vertical translation",f*(c//2)**2,"box height",a//32)
# Numerical check of the powers in the spanner schedule. Downscaled
# examples check the algebra only, not the linear budget threshold.
for m in (4,8,16,32):
    c=4*m**3
    T=1<<(2056*c*m*m).bit_length()
    nu=m*c*c*T
    d=nu.bit_length()-1
    f=m*c**4*T**2
    psi=m*c**6*T**3
    k=m*c**4*T**3
    r=16*c**3*(nu-1)
    a=8*r*k
    L=2*(nu-1)*128*nu*m+f
    assert nu==2**d and nu*nu==m*f and d*m**3<=nu
    assert k%2==0 and 2*T**3<k and 32*c*c*T**3<psi and 8*c**3*L<=psi
    assert 322056*a**3*r*m*nu**4<=322056*128**3*16*m**12*c**40*T**17
print("All four arithmetic test cases passed")
