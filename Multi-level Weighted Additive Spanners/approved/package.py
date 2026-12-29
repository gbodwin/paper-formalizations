from gate import main,sha,unpack,name,read
from pathlib import Path
import zipfile,io,sys,subprocess
assert __debug__
assert subprocess.check_output([sys.executable,'gate.py'])==read('gate.log')
files='CROSSWALK.md Figure1.svg README.md THEOREM5.md figure.py gate.py ledger.py package.py gate.log'.split()
files+=[name('Lean-private-caption','zip')]+[name(k+'-receipts','sha256') for k in ['caption','integrated']]
items={k:read(k) for k in sorted(files)}
def pack():
    stream=io.BytesIO()
    with zipfile.ZipFile(stream,'w') as z:
        body=dict(items)
        body['SHA256SUMS']=''.join(sha(b)+'  '+n+'\n' for n,b in items.items()).encode()
        for k,v in body.items():
            i=zipfile.ZipInfo('MLWAS-2102.05831v3-approved/'+k,(1980,1,1,0,0,0))
            i.create_system=3
            i.external_attr=0o100600<<16
            z.writestr(i,v,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return stream.getvalue()
out=pack()
assert out==pack() and unpack(out,[0,0])==items
p=Path(sys.argv[1])
with p.open('xb') as f:f.write(out)
assert p.read_bytes()==out
print(p.name,len(out),sha(out))
