"""Check the module manifest and the selected declarations against the Lean log."""
import json
import pathlib
import re

if not __debug__:
    raise SystemExit('Run without -O to enable assertions')
d = pathlib.Path(__file__).resolve().parent
log = (d / 'check.log').read_text().splitlines()
assert log[-1] == 'PASS'
assert not any('error:' in line or 'warning:' in line for line in log)
assert (d / 'lean-toolchain').read_text().strip().split(':v')[-1] in log[0]
modules = re.search(r'^for f in (.*); do$', (d / 'verify.sh').read_text(), re.M)[1].split()
roots = json.loads(re.search(r'^roots = (.*)$', (d / 'lakefile.toml').read_text(), re.M)[1])
assert roots == modules
assert sorted(modules) == sorted(p.stem for p in d.glob('*.lean'))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reported = []
seen = []
for line in log[1:-1]:
    if line in modules:
        reported.append(line)
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    assert match, line
    name, deps = match.groups()
    assert set(deps.split(', ')) <= allowed, name
    seen.append((reported[-1], name))
assert reported == modules
declared = []
for module in modules:
    source = (d / (module + '.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source), module
    namespaces = re.findall(r'^namespace ([\w.]+)', source, re.M)
    for name in re.findall(r'#print axioms ([\w.]+)', source, re.M):
        assert len(namespaces) == 1
        declared.append((module, name if '.' in name else namespaces[0] + '.' + name))
assert seen and seen == declared, set(seen) ^ set(declared)
print(len(modules), 'modules and', len(seen), 'selected declarations checked against the Lean log')
