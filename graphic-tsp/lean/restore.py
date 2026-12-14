"""Reconstruct the port of Gupta, Sohrabi and Tunçel from their pinned release.
Supply their ZIP as the sole argument for offline reconstruction.
"""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
from io import BytesIO
import gzip, json, sys, zipfile
base = Path(__file__).resolve().parent
rev = "8325d4d9be5b799b273e103fe1d9187e84d3b464"
url = f"https://raw.githubusercontent.com/Mehrdad-Sohrabi/Graphic-TSP/{rev}/GraphicTSP_Mathlib_Proofs.zip"
digest = "6bc55ecee2fddf636d5e6cabb40ec708ba91c052df7834541544202e91c51280"
if len(sys.argv)>2:
    raise SystemExit("usage: python3 restore.py [path-to-GraphicTSP_Mathlib_Proofs.zip]")
if len(sys.argv)==2:
    data=Path(sys.argv[1]).read_bytes()
else:
    with urlopen(url,timeout=120) as response:
        data=response.read()
if sha256(data).hexdigest()!=digest:
    raise SystemExit("Upstream ZIP digest mismatch")
edits=json.loads(gzip.decompress((base/"upstream-edits.json.gz").read_bytes()))
sources=(base/'manifest.tsv').read_text().splitlines()[1:]
out={}
with zipfile.ZipFile(BytesIO(data)) as z:
    for row in sources:
        name,origin,expected=row.split('\t')
        target=(base/name).resolve()
        if not target.is_relative_to(base) or target.suffix!='.lean':
            raise SystemExit("Invalid target "+name)
        if name in edits:
            path,changes=edits[name]
            lines=z.read("GraphicTSP_Mathlib_Proofs/"+path).decode().splitlines(True)
            for i,j,value in reversed(changes):
                lines[i:j]=[value]
            content=''.join(lines).encode()
        else:
            content=target.read_bytes()
        if sha256(content).hexdigest()!=expected:
            raise SystemExit("Digest mismatch for "+name)
        if target.exists() and target.read_bytes()!=content:
            raise SystemExit("Refusing to overwrite changed file "+name)
        if not target.exists():
            out[target]=content
for target,content in out.items():
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(content)
print("Restored",len(out),"sources. Verified SHA-256 for all",len(sources),"Lean files.")
