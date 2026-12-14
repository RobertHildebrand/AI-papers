# A three-point bound for graphic TSP

Research question and direction by Robert Hildebrand. OpenAI Codex wrote the draft and developed the proposed proofs.

[Paper](main.pdf) · [LaTeX with TikZ figures](main.tex) · [BibTeX](citation.bib)

## Reading the result

For connected simple unweighted graphs with at least three vertices, the paper proves
**72629 ℓ ≤ 100643 L − 56547**, where ℓ is the shortest closed spanning walk length and L is the cut LP optimum. For two vertices the subtraction is 56028. Theorem 6 gives an additional bound using an optimal extreme point. The paper makes no new implementation runtime claim.

Pages 2–3 illustrate the cut relaxation, the expansion of a DFS star, and the role of a common matching. For a different question under degree and connectivity assumptions, see [the scored-DFS note](../scored-dfs/main.pdf).

## Verification

* [Theorem 1](lean/TSP/GraphicBound.lean) and [Theorem 6](lean/RefineBound.lean)
* [Ratio comparisons and tour guarantee](lean/Improvement.lean)
* [Reproduction instructions](lean/README.md) and [audit and replay results](lean/extension.log)

The project extends the [Gupta, Sohrabi and Tunçel proof archive](https://github.com/Mehrdad-Sohrabi/Graphic-TSP). Start in the lean directory and run python3 restore.py before building. It retrieves the pinned upstream release and checks the complete source manifest. The recorded replay covered 15,123 declarations and excluded two compiler-generated workers. The mathematical exposition remains open to human review.

To typeset the paper, run latexmk -pdf main.tex with TikZ installed.
