import os,sys,time,resource,subprocess,json
before=time.monotonic_ns()
result=subprocess.run(sys.argv[1:])
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(command=sys.argv[1:],exit=result.returncode,elapsed_ns=time.monotonic_ns()-before,user_s=r.ru_utime,system_s=r.ru_stime,peak_child_KiB=r.ru_maxrss)),flush=True)
sys.exit(result.returncode)
