"""Build and replay the four supplemental modules. Supply the already compiled base path
or omit it to build the sealed base once in the temporary workspace."""
import os,sys,re,zipfile,hashlib,pathlib,subprocess,shutil,tempfile,time,resource
if not __debug__:raise SystemExit("Enable Python assertions")
P=pathlib.Path
here=P(__file__).resolve().parent
z=here/'StrategyStealing-1911.06907v1-SingleTape-Lean.zip'
assert hashlib.sha256(z.read_bytes()).hexdigest()=='a57503204f09a01c90e1d072e4f2fdc1d7b20f1fcde426955ced70265ba7db36'
with zipfile.ZipFile(z) as f:
 files={P(k).name:f.read(k) for k in f.namelist()}
 assert len(f.namelist())==len(files)==74 and f.testzip() is None
assert {k:hashlib.sha256(b).hexdigest() for k,b in files.items() if k!='MANIFEST.sha256'}=={k:h for h,k in (l.split('  ') for l in files['MANIFEST.sha256'].decode().splitlines())}
names=re.search("modules='([^']+)'",files['verify.py'].decode())[1].split()
assert len(names)==58
mods=['RoleChoice','OneCopy','Branches','ShortWitness']
flags=['-DautoImplicit=false','-DwarningAsError=true','-t0']
def run(*args):
 print(*args,flush=True);subprocess.run(args,check=True)
v=subprocess.check_output(['lean','--version'],text=True)
print(v,flush=True)
assert '4.34.0' in v and '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' in v
arg=P(sys.argv[1]).resolve() if len(sys.argv)>1 else None
with tempfile.TemporaryDirectory() as tmp:
 os.chdir(tmp)
 os.environ['LEAN_PATH']=tmp
 for m in names:
  source=m+'.lean'
  P(source).write_bytes(files[source])
  if arg:
   assert (arg/source).read_bytes()==files[source],m
   shutil.copyfile(arg/(m+'.olean'),m+'.olean')
  else:run('lean',*flags,'-o',m+'.olean',source)
 print("58 base sources match the sealed archive. Using "+('existing' if arg else 'newly built')+" imports.",flush=True)
 start=time.monotonic()
 for m in mods+['SupplementAudit']:
  f=m+'.lean'
  shutil.copyfile(here/f,f)
  if m in mods:
   assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|opaque|native_decide|implemented_by|extern|run_cmd|set_option|initialize|macro|syntax|elab)\b',P(f).read_text())
   run('lean',*flags,'-o',m+'.olean',f)
  else:run('lean',*flags,f)
 for m in mods:run('leanchecker','-v',m)
 run('leanchecker','-v','--fresh','RoleChoice')
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 print(f'PASS supplement wall {time.monotonic()-start:.3f} s, maximum child RSS {r.ru_maxrss} KiB')
