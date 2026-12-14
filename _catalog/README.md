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

## Subjects and open questions

The subjects object in `catalog.js` stores the categories, search aliases, author bylines and clickable keywords for each paper and its companions. Use the same ID as the article. The first subject is the main category. Additional subjects let a paper appear under several filters. Preserve journal manuscript styles and author lists for coauthored papers.

The 18th edition of the research catalogue has 174 numbered entries in 28 topics. The directory in `_catalog/questions.html` follows the manuscript numbering, dates and star ratings. When replacing this edition check the page links, status notes and counts. The illustrated Minkowski article and four statements are stored in `_catalog/minkowski.html`. Rebuild the site from the repository root after edits.
