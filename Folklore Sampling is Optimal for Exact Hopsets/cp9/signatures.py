"""Generate a Lean query file from the archived source, without editing it."""
from pathlib import Path
import re
files = sorted(Path('.').glob('*.lean'))
for f in files:
    print('import',f.stem)
for f in files:
    src=f.read_text()
    ns, = re.findall(r'^namespace ([\w.]+)',src,re.M)
    for name in re.findall(r'^(?:noncomputable )?(?:def|structure|inductive|abbrev) ([^\s(:{]+)',src,re.M):
        print('#print',ns+'.'+name)
    for name in re.findall(r'^theorem ([^\s(:{]+)',src,re.M):
        print('#check',ns+'.'+name)
        print('#print axioms',ns+'.'+name)
