# Packing objectives for integer hulls and irreducible points

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Lean verification](lean/) · [BibTeX](citation.bib)

AI-generated working draft prepared by OpenAI ChatGPT at Robert Hildebrand's request, December 14, 2026. Independent review and priority checks remain open.

A feasible lattice point is irreducible if it is never the midpoint of two distinct feasible lattice points. Every integer hull vertex has this property. The proof assigns a set of nearly optimal objectives to each irreducible point and bounds how many such sets can cover any one objective.

| Location | Claim | Verification |
| --- | --- | --- |
| Theorem 1 | A linear bound in the maximum absolute full minor Δ, with no dependence on the row count or right-hand side | Lean for integral input |
| Theorem 2 and §3 | The best dimension coefficient has logarithm (n/2) log n + O(n). Linear growth occurs at every determinant budget in fixed dimension n ≥ 2. | Written proofs |
| Theorem 3 | A flatness bound for all irreducible points in terms of the number of feasible lattice points | Written proof |
| §5 | Deterministic vertex enumeration for bounded inputs and randomized sampling of irreducible points | Written analysis |
| Theorem 4 and §6 | Mixed-integer bound with an additional logarithmic factor from the continuous block and examples showing why it is necessary | Written proofs |

The flatness argument extends the vertex argument in [Midpoint triples and quantitative Helly numbers](../quantitative-helly/). Its external input is [Letwin, Reis and Rothvoss, Corollary 1.4](https://arxiv.org/abs/2610.29238v2). The determinant proofs are independent of that input.

## Reproduction

Run `latexmk -pdf main.tex` here to build the paper. Run `bash lean/verify.sh` to check the elementary bound. The [Lean README](lean/README.md) describes the pinned dependency, the locally tested build route and the scope of the result.

## Citation

Use [citation.bib](citation.bib) with the relevant commit hash when citing a particular version.
