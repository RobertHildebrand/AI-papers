# Greedy depth-first search and graphic routing

[Paper](main.pdf) · [LaTeX with TikZ figures](main.tex) · [BibTeX](citation.bib) · [Earlier graphic TSP paper](../graphic-tsp/)

Working draft, December 14, 2026. Research direction by Robert Hildebrand. OpenAI Codex wrote the draft and developed the proposed proofs. Independent review is pending.

## Results

- **Pages 1–2.** At each DFS step choose an unvisited neighbor with the most visited neighbors. On a connected simple 4-regular graph, at most 4(n+1)/19 vertices have no children. For every positive integer k, a legal run on 19k−1 vertices has 4k leaves. This is a worst-case statement over tie choices.
- **Pages 3–6.** The scored search for routing differs from the leaf rule. The argument applies the earlier three-point estimates to the objective optimized by StarMatch. The reduction of Traub, Vygen and Zenklusen then gives 100643/72629 + η for graphic path TSP with arbitrary endpoints, for each fixed η > 0. The benchmark is the optimal path cost.
- **Pages 7–8.** For a fixed tour after contracting the depots, one minimum-weight perfect matching chooses the depot endpoints and minimizes the cost of the extra edges required for parity.
- **Pages 9–10.** Let h and L be the order and cut LP value after contraction, with h ≥ 3. If L ≥ 1.10h and parity repair costs at most 0.03L, the multi-depot ratio is below 1.391774. A sufficient condition for contraction to preserve the optimum and a four-vertex obstruction illustrate the scope of the result.

## Reproduce the checks

Run these commands here with Python 3.9 or later, assertions enabled, and a TeX installation with latexmk and TikZ.

```sh
python3 check_leaves.py
python3 check_repair.py
latexmk -pdf -halt-on-error main.tex
```

[check_leaves.py](check_leaves.py) accepts positive block counts as arguments. The default includes the 18,999-vertex example. [check_repair.py](check_repair.py) checks the coefficient identities with rational arithmetic and compares 27,888 small matching costs against exhaustive assignment and repair. It also checks the path and flexible-endpoint examples.

The matching checker uses exponential subset enumeration for small tests. Neither script implements the full TSP approximation algorithm. The [Lean project](../graphic-tsp/lean/) covers the earlier tour bounds. The new proofs in this paper have no Lean verification.
