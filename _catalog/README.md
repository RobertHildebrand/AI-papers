# Updating the AI Papers catalog

GitHub Pages serves the repository's root `index.html`. Edit the source here and rebuild the page to keep search, deep links, video previews and the theorem index intact.

* Add a paper to `entries.json` following a neighboring entry. Keep existing IDs stable. Gallery entries use a poster and a link to their video page.
* For papers with indexed proofs, use `papers.py` and `results.py` instead. Additional links for these papers go in `links.json`. The topic must match a filter in `build.py`.
* Edit the layout in `build.py`, `cards.py` and `indexer.py`. The styles and interactive controls live in `catalog.css` and `catalog.js` in the repository root.

From the repository root, run the following commands with Python 3.

```sh
python3 -B _catalog/build.py
python3 -m http.server 8000
```

Check the preview at <http://localhost:8000/> including the anchors `#graphic-tsp`, `#results` and `#robotics`. Commit the regenerated `index.html` together with the source changes. If another update lands first, merge the source changes and regenerate the page.
