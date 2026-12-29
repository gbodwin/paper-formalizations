from pathlib import Path
from zipfile import ZipFile, ZipInfo
import hashlib,sys
root=Path(__file__).resolve().parent
names='RoleChoice.lean OneCopy.lean ShortWitness.lean Branches.lean SupplementAudit.lean Ledger.md review.py review.log verify.py transcript.log lean-toolchain pack.py StrategyStealing-1911.06907v1-SingleTape-Lean.zip'.split()
files={k:(root/k).read_bytes() for k in names}
files['MANIFEST.sha256']=''.join(hashlib.sha256(files[k]).hexdigest()+'  '+k+'\n' for k in sorted(files)).encode()
with ZipFile(sys.argv[1],'x') as z:
 for k in sorted(files):
  i=ZipInfo('Strategy-v1-SourceAudit/'+k,(2019,11,15,0,0,0))
  i.create_system=3;i.external_attr=0o100644<<16
  z.writestr(i,files[k])
