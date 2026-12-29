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
proof = '29c1ef8a4300cff8d50a72be94d6612dffd2ef20'
deps = json.loads((paper.parent / 'lake-manifest.json').read_text())['packages']
assert {pkg['name']:pkg['rev'] for pkg in deps} == dict(line.split('\t') for line in (evidence/'dependencies.tsv').read_text().splitlines())
modules = {p.stem: p for p in (paper / 'LengthExpander').glob('*.lean')}
assert len(modules) == 59
expected = Counter('LengthExpander.'+name for name in modules)
index = (paper / 'LengthExpander.lean').read_text()
assert Counter(re.findall(r'^import (\S+)$', index, re.M)) == expected
entries = (evidence / 'sources.sha256').read_text().splitlines()
assert len(entries) == 71
for line in entries:
    digest, path = line.split('  ',1)
    assert sha256((paper / path).read_bytes()).hexdigest() == digest, path
assert {f'LengthExpander/{name}.lean' for name in modules} <= {line[66:] for line in entries}
previous = evidence/'previous-inputs.sha256'
assert sha256(previous.read_bytes()).hexdigest() == '7503233765ee4213b801e68d2309a6f987a29617c3c8b86c22dd2234a407de34'
assert sha256((evidence/'sources.sha256').read_bytes()).hexdigest() == '8aa198334d9199390f985808febe351963fae71a5bcead4b7e7792e5df1b43e2'
prior = previous.read_text().splitlines()
prior_modules = [line.split('  ') for line in prior if line[66:].startswith('LengthExpander/')]
assert len(prior_modules) == 58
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
assert 'PASS: 773 LengthExpander declarations; allowed axioms [propext, Classical.choice, Quot.sound]' in logs['replay']
assert logs['replay'].rstrip().endswith('All module checks passed')
assert 'replaying LengthExpander with --fresh' in logs['fresh']
assert logs['fresh'].rstrip().endswith('Fresh replay passed')
assert sha256((evidence/'DirectAudit.lean').read_bytes()).hexdigest() in logs['direct']
assert 'PASS direct traversal of 773 roots and 21346 total reachable constants. Axioms [Quot.sound, Classical.choice, propext]' in logs['direct']
inv = json.loads((evidence / 'inventory.json').read_text())
assert inv['proof_commit'] == proof
assert inv['approved_exponent_replacements'] == ['Theorem 1.3','Theorem 4.1','Theorem 5.1']
assert inv['approved_definition'] == 'Definition 2.13'
assert inv['zero_exception'] == 'E is empty or (N = 0 and every edge has strictly positive capacity)'
assert not inv['literal_source_certification']
assert inv['approved_appendix'] == ['Definition A.1','Lemma A.2','Definition A.5','Lemma A.6','Lemma A.7']
assert inv['approved_representation'] == 'Separate outgoing and incoming copies, full order 2N and every one-role selection of order N at actual prefixes'
assert inv['pending_decisions'] == []
assert (evidence/'representation.log').read_text() in logs['replay']
body = modules['AppendixProposal'].read_bytes().split(b'\n',3)[3]
assert sha256(body).hexdigest() == 'bd317f5cb85c5d95011550da7e0bc5513164143a2a7090d1f9fbc0200d7b01dc'
for decl in ['union_A2','existence_A3','count_layers','repaired_A6','literal_A6','directed_A6','once','repaired_A7','attaining_A7','literal_A7','role_transfer','directed_A7','all_cuts','layered_volume']:
    assert f"'LengthExpander.AppendixProposal.{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in logs['replay']
assert json.loads((paper/'SOURCE.json').read_text())['proof_commit'] == proof
for decl in ['approved_A1','approved_A2','approved_zero_iff','approved_decomposition','approved_degree_decomposition']:
    assert f"'LengthExpander.{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in logs['replay']
labels = [item['id'] for item in inv['items']]
assert len(set(labels)) == len(labels) == 34
assert labels == re.findall(r'^### \[([^]]+)\]', (evidence/'INVENTORY.md').read_text(), re.M)
assert [x.split()[1] for x in labels] == [l.split('\t')[0] for l in (evidence/'numbered.tsv').read_text().splitlines()]
for item, line in zip(inv['items'], (evidence/'numbered.tsv').read_text().splitlines(), strict=True):
    label, status, declarations, scope = line.split('\t')
    assert (label, status, scope) == (item['id'].split()[1], item['status'], item['scope'])
    assert declarations.split(',') == list(item['declaring_modules'])
    for decl, sources in item['declaring_modules'].items():
        for name in sources:
            assert re.search(r'\b(?:theorem|structure|def|abbrev) '+re.escape(decl)+r'\b',modules[name].read_text()), (name,decl)
for p in [paper/'verification/sharp/ARGUMENT.md', paper/'README.md',paper/'CORRECTION_LEDGER.md',*evidence.glob('*.md')]:
    for url in re.findall(r'\]\((.*?)\)',p.read_text()):
        if '://' not in url:
            assert (p.parent / url).exists(), (p,url)
assert subprocess.check_output([sys.executable,str(evidence/'check_source_examples.py')]) == (evidence/'examples.log').read_bytes()
assert subprocess.check_output([sys.executable,str(evidence/'check_appendix_examples.py')]) == (evidence/'appendix-examples.log').read_bytes()
assert (evidence/'appendix-examples.log').read_text() in logs['replay']
assert subprocess.check_output([sys.executable,str(evidence/'check_representation.py')]) == (evidence/'representation.log').read_bytes()
print('PASS 59 modules, clean build, both audits, individual replays, fresh root, 34 numbered items, local links and finite examples')
