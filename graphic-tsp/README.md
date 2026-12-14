# A three-point bound for graphic TSP

Research question and direction by Robert Hildebrand. OpenAI Codex wrote the draft and developed the proposed proofs.

[Paper](main.pdf) · [LaTeX with TikZ figures](main.tex) · [BibTeX](citation.bib)

The companion paper [Greedy depth-first search and graphic routing](../dfs-leaves/main.pdf) develops the algorithmic argument and applications to path and multi-depot TSP. Its [checks and verification scope](../dfs-leaves/) are separate from the Lean results here.

## Reading the result

For connected simple unweighted graphs with at least three vertices, the paper proves
**72629 ℓ ≤ 100643 L − 56547**, where ℓ is the shortest closed spanning walk length and L is the cut LP optimum. For two vertices the subtraction is 56028. Theorem 6 gives an additional bound using an optimal extreme point. The paper makes no new implementation runtime claim.

The leading coefficient decreases from GST’s Lean-verified 14524/10481 to 100643/72629. The absolute decrease is 24313/761224549, approximately 0.0000319393. Relative to the old coefficient this is a 0.002305% reduction.

**Theorem 1A, page 2.** If L ≥ (1+ε)n with ε ≥ 0, put s = ε/(1+ε). For n ≥ 3 the ratio ℓ/L is strictly below the minimum of

- 100643/72629
- (14524 − 80s)/10481
- (260 − 56s)/187
- (452791 − 105230s)/325476

At L ≥ 1.10n the bound is below 1.361774. The better of GST’s Table 2 Lean coefficient and their excess-dependent equation (57) gives 1.366478 after upward rounding. The paper also compares the standard tree-plus-join bound, which is stronger for sufficiently large excess.

Pages 3–4 illustrate the cut relaxation, the expansion of a DFS star, and the role of a common matching. For a different question under degree and connectivity assumptions, see [the scored-DFS note](../scored-dfs/main.pdf).

## Verification

* [Theorem 1](lean/TSP/GraphicBound.lean) and [Theorem 6](lean/RefineBound.lean)
* [Theorem 1A and its three companion inequalities](lean/TSP/Epsilon.lean)
* [Ratio comparisons and tour guarantee](lean/Improvement.lean)
* [Reproduction instructions](lean/README.md) and [audit and replay results](lean/epsilon.log)

The project extends the [Gupta, Sohrabi and Tunçel proof archive](https://github.com/Mehrdad-Sohrabi/Graphic-TSP). Start in the lean directory and run python3 restore.py before building. It retrieves the pinned upstream release and checks the complete source manifest. The recorded replay covered 15,298 declarations and excluded two compiler-generated workers. The mathematical exposition remains open to human review.

To typeset the paper, run latexmk -pdf main.tex with TikZ installed.
