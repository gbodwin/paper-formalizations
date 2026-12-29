"""Compare the browsable files to the exact release. Use --proof for a full local build."""
import hashlib,io,sys,zipfile,subprocess,tempfile
from pathlib import Path
assert __debug__
root=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def unpack(blob):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        assert z.testzip() is None
        rows={n.split('/',1)[1]:z.read(n) for n in z.namelist()}
        assert len(rows)==len(z.namelist())
        assert rows.pop('SHA256SUMS')==''.join(sha(v)+'  '+k+'\n' for k,v in sorted(rows.items())).encode()
        return rows
def inner(d,tail):
    [b]=[v for k,v in d.items() if k.endswith(tail+'.zip')]
    return unpack(b)
def members():
    b=(root/'MLWAS-2102.05831v3-Lean-private-approved-20261229.zip').read_bytes()
    assert sha(b)=='1dbba38e3adaad9ea9016b9ba4df8b2ef003e7dfbb2cb9ff89977e1109fe85a2'
    release=unpack(b)
    fig=inner(release,'caption-20261229')
    math=inner(fig,'integrated-20261229')
    pre=inner(math,'internal-20261228')
    orig=inner(math,'original-claims-20261226')
    first=inner(pre,'theorem5-first-set-20261228')
    corr=inner(first,'theorem5-correction-20261227')
    handoff=inner(pre,'local-handoff-20261228')
    base=inner(first,'r7-20261226')
    files={'approved/'+k:v for k,v in release.items()}
    files['approved/SHA256SUMS']=''.join(sha(v)+'  '+k+'\n' for k,v in sorted(release.items())).encode()
    for row in pre['BaseInputs.sha256'].decode().splitlines():
        d,k=row.split('  ',1)
        assert sha(base[k])==d
        files['base/'+k]=base[k]
    assert len(pre['BaseInputs.sha256'].splitlines())==92
    blocks=[(orig,'Base Binary Cycle Rates Priority Lower Optimal Finite Coin Pieces Gifts Prepare Sampled Claims Bernoulli Success Trial'),
        (pre,'Layer Corridor Purchases LayerCount Failure Purge Spending Necessary Replay Contrast'),
        (corr,'LastLevel RoundFive SectionTwo IntegerLogs Disconnected CorrectedFive'),
        (first,'FirstSet RetryBound GridLimit SearchState Adaptive Approved'),
        (handoff,'FigureOne Clusters'),(math,'ExactSkip Consequences Integrated'),(fig,'Caption')]
    for source,names in blocks:
        for m in names.split():files['extensions/'+m+'.lean']=source[m+'.lean']
    assert fig['FigureOne.lean']==handoff['FigureOne.lean']
    assert len([k for k in files if k.endswith('.lean')])==133
    return files,math,fig
if __name__=='__main__':
    files,math,fig=members()
    for k,b in files.items():assert (root/k).read_bytes()==b,k
    def run(d,*args):subprocess.run(args,check=True,cwd=d)
    run(root/'approved',sys.executable,'-B','gate.py')
    print('Verified 133 Lean files and all approved contents against the exact archive.',flush=True)
    if sys.argv[1:]==['--proof']:
        base=root/'base'
        run(base,'lake','build','MLWAS')
        run(base,sys.executable,'verify.py')
        for source,tests in [(math,'checks.py'),(fig,'finite.py')]:
            with tempfile.TemporaryDirectory() as wd:
                for k,v in source.items():
                    p=Path(wd)/k
                    assert p.parent==Path(wd)
                    p.write_bytes(v)
                run(wd,sys.executable,'verify.py',str(base))
                run(wd,sys.executable,tests)
