import csv, hashlib, re, tarfile
from pathlib import Path
from io import StringIO
files={p.name:p.read_bytes() for p in Path('.').glob("*.lean")}
legacy=list(csv.DictReader(open('proof-map.csv')))
files.update({p.name:p.read_bytes() for p in Path("supplement").glob("*.lean")})
links=[]
def add(loc,label,fn,name,ln=None):
    raw=files[fn]
    hits=[i for i,l in enumerate(raw.decode().splitlines(),1)
        if re.match("^(theorem|def|abbrev|structure) "+re.escape(name)+r"\b",l)]
    assert len(hits)==1 and (not ln or hits[0]==int(ln)),(fn,name,hits,ln)
    links.append([loc,label,fn,hits[0],name,hashlib.sha256(raw).hexdigest()])
for row in legacy:
    add(row["PDF"],row['label'],row['file'],row['declaration'],row['line'])
for row in csv.DictReader(open('additional-map.csv')):
    assert None not in row and row['Reading'],row
    for link in row['Lean'].split():
        m,d=link.split('.',1)
        add(row["PDF"],row["Claim"],m+'.lean',d)
with open("locations.csv","w",newline="") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow(["PDF","Claim","File","Line","Declaration","SHA256"])
    out.writerows(links)
print(len(legacy),'original plus', len(links)-len(legacy),'additional links matched to file hashes and declaration lines.')
for fn,src in files.items():
    if fn in ('Audit.lean','ExtensionAudit.lean','ReleaseAudit.lean'):continue
    assert not re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|partial|run_cmd|elab|macro|opaque)\b',src),fn
print("No forbidden proof bypasses found in",len(files)-3,"mathematical modules.")
