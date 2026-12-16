"""Check the content hashes, Lean source inventory, and the recorded verification log."""
import ast, hashlib, re, tomllib
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable Python assertions")
root=Path(__file__).resolve().parent.parent
proof=root/'LpReviewed'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
records=(root/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines()
manifest={}
for line in records:
    name=line[66:]
    p=(root/name).resolve()
    assert p.is_relative_to(root) and name not in manifest and line[64:66]=='  ',name
    assert digest(p)==line[:64],name
    manifest[name]=line[:64]
names={p.stem for p in proof.glob('*.lean')}
lake=tomllib.loads((proof/'lakefile.toml').read_text(encoding='utf8'))
assert lake['require'][0]['rev']=='0df444a360eaa60ab8c11dca51a86af692955474'
assert (proof/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
assert len(names)==62 and set(lake['lean_lib'][0]['roots'])==names
src=ast.parse((proof/'verify.py').read_text(encoding='utf8'))
checks=next(ast.literal_eval(n.value) for n in src.body if isinstance(n,ast.Assign) and 
            isinstance(n.targets[0],ast.Name) and n.targets[0].id=='CHECKS')
assert set(checks)==names
log=(proof/'verification.log').read_text(encoding='utf8')
assert 'Lean (version 4.33.1,' in log
expected=[]
for name in sorted(names):
    p=proof/(name+'.lean')
    code=p.read_text(encoding='utf8')
    assert 'LpReviewed/'+p.name in manifest
    assert log.splitlines().count(p.name+' '+digest(p))==1
    assert checks[name]==re.findall(r'^#print axioms Frontier\.([\w.]+)',code,re.M),name
    expected+=checks[name]
assert len(set(expected))==len(expected)==178
reports=[l for l in log.splitlines() if 'depends on axioms:' in l]
assert sorted(reports)==sorted("'Frontier."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in expected)
assert 'Replay.lean '+digest(proof/'audit'/'Replay.lean') in log
assert 'Replaying 540 declaration names from 62 modules' in log
assert 'PASS: project declarations replayed over external imports' in log
assert log.strip().endswith('PASS 62 modules. All sources compiled in an empty build directory.')

readme=(root/'README.md').read_text(encoding='utf8')
table=readme.split('## Guide to the proofs')[1].split('## Additional checks')[0]
rows=[x.split('|') for x in table.splitlines() if x.startswith('|')][2:]
assert len(rows)==12
modules=[]
for row in rows:
    name=row[2].strip()
    modules.append(name)
    keys=re.findall(r'\x60([a-z]\w+)\x60',row[3])
    assert len(keys)>0 and set(keys)<=set(checks[name]),(name,keys)
paper=(root/'Paper'/'Lehmer-Lp.tex').read_text(encoding='utf8')
table2=paper.split(r'\section*{Formal verification}')[1].split(r'\begin{thebibliography}')[0]
assert modules==re.findall(r'\\texttt\{(\w+)\}',table2)
print("PASS",len(manifest),"file hashes,",len(names),"proof modules,",len(expected),"recorded axiom reports,",len(modules),"principal modules matched to the paper")
