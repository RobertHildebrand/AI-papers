"""Run with lake env python3 verify.py from the project root."""
import os, re, subprocess, tempfile, shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
files = sorted(Path("Minkowski").glob("*.lean"))
mods = {p.stem:p for p in files}
names = []
for p in files:
    ns = []
    for line in p.read_text().splitlines():
        if line.startswith("namespace "): ns.append(line.split()[1])
        if line.startswith("end "): ns.pop()
        m = re.search(r"^(?:omit .* in )?theorem ([^ ]+)",line)
        if m: names.append(".".join(ns+[m[1]]))
root = "".join("import Minkowski."+n+"\n" for n in mods)
audit = "import Minkowski\n"+"".join("#print axioms "+n+"\n" for n in names)
assert Path("Minkowski.lean").read_text()==root
assert Path("Audit.lean").read_text()==audit
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    (d/"Minkowski").mkdir()
    for p in files+[Path("lean-toolchain"),Path("Minkowski.lean"),Path("Audit.lean")]:
        shutil.copy(p,d/p)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([tmp]+[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p and Path(p).resolve()!=Path.cwd()])
    def run(*args):
        r = subprocess.run(["lean",*args],cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode or "sorry" in r.stdout:
            raise RuntimeError(r.stdout)
        return r.stdout
    print(run("--version").strip(),flush=True)
    def build(p):
        output = run("-o",p.with_suffix(".olean"),p)
        if output: print(output)
        print("Checked",p,flush=True)
    pending = dict(mods)
    with ThreadPoolExecutor(max_workers=3) as pool:
        while pending:
            ready = [n for n,p in pending.items() if not set(re.findall(r"^import Minkowski\.(\w+)",p.read_text(),re.M)).intersection(pending)]
            assert ready
            list(pool.map(build,[pending.pop(n) for n in ready]))
    build(Path("Minkowski.lean"))
    log = run("Audit.lean")
    print(log, end="")
    for name in names:
        m = re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
        assert m, name
        if m[1]: assert set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}, name
    print("Passed",len(names),"public theorem audits across",len(files),"modules.")
