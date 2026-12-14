"""Check the working-paper PDFs after compiling. Requires Poppler's pdftotext."""
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent.parent
manifest = json.loads((root / '_catalog/series.json').read_text())
index = (root / 'index.html').read_text()
pages = {}
for item in manifest:
    path = item['path']
    src = (root / path).with_suffix('.tex')
    if src.name == 'illustrated.tex':
        src = src.with_name('main.tex')
    manuscript = src.read_text()
    assert 'SeriesInk' in manuscript and all(word in manuscript for word in item['keywords']), path
    pdf = subprocess.check_output(['pdftotext', '-layout', str(root / path), '-']).decode()
    pages[path] = pdf.split('\f')[:-1]
    assert pages[path] and 'Keywords' in pages[path][0], path
    for i,page in enumerate(pages[path],1):
        assert 'AI PAPERS' in page and '??' not in page, (path, i)

questions = pages['open-problems/main.pdf']
links = re.findall(r'id="question-(\d+)".*?href="open-problems/main.pdf#page=(\d+)"', index)
assert len(links) == 174
destinations = subprocess.check_output(['pdfinfo', '-dests', str(root / 'open-problems/main.pdf')]).decode()
numbers = {n:p for p,n in re.findall(r'^\s*(\d+)\s+.*?"entry\.(\d+)"', destinations, re.M)}
assert len(numbers) == len(links) == len(dict(links))
assert numbers == dict(links)
for n,p in links:
    assert re.search(r'^\s*'+n+r'\.\s+',questions[int(p)-1],re.M), (n,p)
print(len(pages), 'PDFs,', sum(map(len,pages.values())), 'pages,',len(links),'question destinations')
