import re, hashlib, json, pathlib, sys
p=pathlib.Path(sys.argv[1]).read_bytes()
lines=p.splitlines(keepends=True)
assert len(lines)==1074 and all(l.startswith(f'L{i}@P'.encode()) for i,l in enumerate(lines))
assert b'arXiv:2102.11360v1' in lines[0]
print(json.dumps(dict(url='https://arxiv.org/pdf/2102.11360v1',title='Partially Optimal Edge Fault-Tolerant Spanners',version='2102.11360v1',representation='Complete web PDF reader open() output, numbered L0 through L1073 including page labels, original UTF-8, LF after every line. Excludes response header. No raw PDF hash available.',size=len(p),sha256=hashlib.sha256(p).hexdigest(),lineChunks=[dict(start=i,sha256=hashlib.sha256(b''.join(lines[i:j])).hexdigest()) for i,j in zip(range(0,len(lines),100),range(100,len(lines)+100,100))]),indent=2))
