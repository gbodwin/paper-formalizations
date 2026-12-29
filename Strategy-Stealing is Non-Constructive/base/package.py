"""Run from the source directory with a new output path."""
if not __debug__: raise SystemExit('Enable Python assertions')
import sys,hashlib,pathlib,zipfile
root=pathlib.Path(__file__).resolve().parent
manifest=root/'MANIFEST.sha256'
names=[]
for line in manifest.read_text().splitlines():
    digest,name=line.split('  ',1)
    assert pathlib.Path(name).name==name and name not in ('.','..')
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest
    names.append(name)
with zipfile.ZipFile(sys.argv[1],'x') as out:
    for name in sorted(names+[manifest.name]):
        info=zipfile.ZipInfo('StrategyStealing-v1-single-tape/'+name,(2019,11,15,0,0,0))
        info.create_system=3
        info.external_attr=0o100644<<16
        out.writestr(info,(root/name).read_bytes())
