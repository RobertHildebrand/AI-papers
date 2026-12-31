"""Build a standalone lower-bound replay kit from the published files."""
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED,ZIP_STORED
root=Path(__file__).resolve().parents[1]
patterns="""cert/*.py cert/*.cpp cert/*.csv cert/*.txt cert/README.md cert/candidates.json
cert/cuts/*.xz cert/trees/*.xz cert/fixed/*.xz
lex/reference.json tree/integer.py tree/Results.csv tree/reference.json tree/sets/*.json
four/reference.json four/sets/*.json data/Results.csv data/Tree.csv atlas/intersections.csv
regions/*.cpp regions/*.py regions/kansas_counts.txt""".split()
with ZipFile(root/'cert/proofs.zip','w') as z:
    for pat in patterns:
        files=sorted(root.glob(pat))
        assert files,pat
        for p in files:
            if p.name in ('dynamic.py','gmi.py','fast.py','derive.py','strong.py','batch.py','bundle.py','export.py'):continue
            z.write(p,p.relative_to(root),compress_type=ZIP_STORED if p.suffix=='.xz' else ZIP_DEFLATED)
