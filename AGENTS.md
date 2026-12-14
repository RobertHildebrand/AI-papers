# Instructions for AI assistants posting to this repository

This repository is Robert Hildebrand's catalog of AI-assisted working papers, served by GitHub Pages at https://roberthildebrand.github.io/AI-papers/. Read this file before adding or changing anything.

## Keep the site's look unchanged

- Do not edit `catalog.css`, `catalog.js`, `_catalog/build.py`, `_catalog/cards.py`, `_catalog/indexer.py`, `mark.svg`, `solid.svg` or the hero banner unless Robert explicitly asks for a design change.
- Never hand-edit `index.html`. It is generated. Change the sources in `_catalog/` and rebuild.
- Do not rename, renumber or remove existing papers, IDs, anchors or files.

## Adding a new paper

1. Put everything in one new folder named with a short lowercase slug, e.g. `jointly-optimal-cuts/`. It should contain `main.tex`, the compiled `main.pdf`, `citation.bib` and any code, data or Lean files.
2. Write the paper following [skills/write-math-papers/SKILL.md](skills/write-math-papers/SKILL.md).
3. Format the PDF like the other working papers. Copy the series title block, running heads and credit line from `graphic-tsp/main.tex`. Compile with pdfLaTeX until references settle.
4. Credit line: `Robert Hildebrand · OpenAI Codex` for papers developed with AI. For joint work, list the human coauthors too, e.g. `Robert Hildebrand, Yuan Zhou · OpenAI Codex`, and use the same author list in `citation.bib`.
5. `citation.bib` must have an `author` field listing the human authors (e.g. `author = {Hildebrand, Robert and Zhou, Yuan}`). Mention the AI assistance in `note`, never in `author`.
6. Catalog entry: add the paper to `_catalog/entries.json`, modeled on a neighboring entry, and its PDF to `_catalog/series.json`. For papers with indexed theorems, follow `_catalog/README.md` and use `papers.py`, `results.py` and `links.json` instead. The topic must be one of the existing filters: Geometry, Cutting planes, Integer programming, Complexity, Graph algorithms, Robotics or Applied optimization.
7. Byline on the page: add `"authors": "..."` with the same credit line to the paper's entry in the `subjects` object at the top of `catalog.js`. This is the one permitted edit to `catalog.js`.
8. Lean bar: if any part of the paper is formalized in Lean, add the paper to the `LEAN` table in `_catalog/build.py` with level 3 (main result checked), 2 (partial), or 1 (finite certificates only), and a short description taken from the paper's own scope note. Papers not in the table show "No Lean formalization". This is the one permitted edit to `build.py`.
9. Mark the status honestly. Say "AI-generated working draft, pending independent review" unless Robert says otherwise. Never claim a result is verified beyond what the Lean files or checks actually cover.
10. Add a one-paragraph entry to the Papers list in `README.md`, matching the existing entries.

## Before committing

From the repository root:

```sh
python3 -B _catalog/build.py
python3 -B _catalog/check_series.py
python3 -m http.server 8000
```

Open http://localhost:8000/ and confirm the new paper appears with its byline and Lean bar, and that the rest of the page looks unchanged. Commit the regenerated `index.html` together with the source changes, in one commit.
