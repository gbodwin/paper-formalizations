"""Validate evidence and check coverage. Run from any directory with Python 3."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
import re
import sys
import subprocess

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
evidence = Path(__file__).resolve().parent
paper = evidence.parent.parent
proof = 'f2e1b17ef74eb1e5522061a21d02c7f40a3c3b6d'
deps = json.loads((paper.parent / 'lake-manifest.json').read_text())['packages']
assert {pkg['name']:pkg['rev'] for pkg in deps} == dict(line.split('\t') for line in (evidence/'dependencies.tsv').read_text().splitlines())
modules = {p.stem: p for p in (paper / 'LengthExpander').glob('*.lean')}
assert len(modules) == 56
expected = Counter('LengthExpander.'+name for name in modules)
index = (paper / 'LengthExpander.lean').read_text()
assert Counter(re.findall(r'^import (\S+)$', index, re.M)) == expected
entries = (evidence / 'sources.sha256').read_text().splitlines()
assert len(entries) == 66
for line in entries:
    digest, path = line.split('  ',1)
    assert sha256((paper / path).read_bytes()).hexdigest() == digest, path
assert {f'LengthExpander/{name}.lean' for name in modules} <= {line[66:] for line in entries}
prior = (evidence.parent/'prior-f673fa0'/'sources.sha256').read_text().splitlines()
prior_modules = [line.split('  ') for line in prior if line[66:].startswith('LengthExpander/')]
assert len(prior_modules) == 55
for digest, path in prior_modules:
    assert sha256((paper / path).read_bytes()).hexdigest() == digest, path
logs = {x: (evidence / (x+'.log')).read_text() for x in ['clean','replay','fresh','direct']}
for name, data in logs.items():
    assert proof in data, name
    assert not re.search(r"error:|declaration uses 'sorry'|sorryAx|unknown constant", data), name
assert 'test ! -e .lake/build' in logs['clean'].replace(chr(39), '')
assert logs['clean'].rstrip().endswith('Clean build passed')
assert Counter(re.findall(r'Built (LengthExpander\S*) ',logs['clean'])) == expected + Counter(['LengthExpander'])
assert Counter(re.findall(r'^replaying (LengthExpander\.\w+)$',logs['replay'],re.M)) == expected
assert 'PASS: 703 LengthExpander declarations; allowed axioms [propext, Classical.choice, Quot.sound]' in logs['replay']
assert logs['replay'].rstrip().endswith('All module checks passed')
assert 'replaying LengthExpander with --fresh' in logs['fresh']
assert logs['fresh'].rstrip().endswith('Fresh replay passed')
assert sha256((evidence/'DirectAudit.lean').read_bytes()).hexdigest() in logs['direct']
assert 'PASS direct traversal of 703 roots and 21193 total reachable constants. Axioms [Quot.sound, Classical.choice, propext]' in logs['direct']
inv = json.loads((evidence / 'inventory.json').read_text())
assert inv['proof_commit'] == proof
assert inv['approved_exponent_replacements'] == ['Theorem 1.3','Theorem 4.1','Theorem 5.1']
assert inv['approved_definition'] == 'Definition 2.13'
assert inv['zero_exception'] == 'E is empty or (N = 0 and every edge has strictly positive capacity)'
assert not inv['literal_source_certification']
assert 'pending_decision' not in inv
assert json.loads((paper/'SOURCE.json').read_text())['proof_commit'] == proof
for decl in ['approved_zero_iff','approved_decomposition','approved_degree_decomposition']:
    assert f"'LengthExpander.{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in logs['replay']
labels = [item['id'] for item in inv['items']]
assert len(set(labels)) == len(labels) == 34
assert labels == re.findall(r'^### \[([^]]+)\]', (evidence/'INVENTORY.md').read_text(), re.M)
assert [x.split()[1] for x in labels] == [l.split('\t')[0] for l in (evidence/'numbered.tsv').read_text().splitlines()]
for item in inv['items']:
    for decl, sources in item['declaring_modules'].items():
        for name in sources:
            assert re.search(r'\b(?:theorem|structure|def|abbrev) '+re.escape(decl)+r'\b',modules[name].read_text()), (name,decl)
for p in [paper/'README.md',paper/'CORRECTION_LEDGER.md',*evidence.glob('*.md')]:
    for url in re.findall(r'\]\((.*?)\)',p.read_text()):
        if '://' not in url:
            assert (p.parent / url).exists(), (p,url)
assert subprocess.check_output([sys.executable,str(evidence/'check_source_examples.py')]) == (evidence/'examples.log').read_bytes()
print('PASS 56 modules, clean build, both audits, individual replays, fresh root, 34 numbered items, local links and finite examples')
