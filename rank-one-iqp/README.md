# A parameterized strengthening of the Pardalos–Vavasis hardness theorem

[Paper](main.pdf) · [LaTeX](main.tex) · [Exact arithmetic checks](check_rank_one.py) · [Citation](citation.bib)

Research question and direction by Robert Hildebrand. AI-generated draft and proposed proofs by OpenAI Codex (GPT-6.3 Astra). Independent review is pending. Priority has not been established.

The proposed reduction represents a k-clique on an M-vertex graph with 2k variables. It uses one negative square, as in Pardalos and Vavasis (1991). The dimension depends only on the number of selected vertices. Coefficient magnitudes grow with the radix encoding.

The objective is nonnegative on a nonempty bounded polytope. A clique gives an integral zero. In the absence of a clique every real feasible point has value at least one. This gives the same decision gap for any choice of integer coordinates. Section 4 derives the ETH bounds, including the polynomial-input-size restriction via grouped 3-SAT.

## Reproduction

From this directory, run the following commands with Python 3 and a LaTeX installation including TikZ, AMS packages, geometry and hyperref.

    python3 check_rank_one.py
    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

Expected counts are 5,808 rational rounding cases (including ties), 4,608 pairs of a binary relation and a digit assignment on a three-element alphabet, and 4,096 pairs of a graph and an ordered triple on four vertices. The script tests local inequalities on a grid and forbidden rows at exact encodings. The universal real gap follows from the rounding lemma in Section 3 and is not certified by the finite checks.
