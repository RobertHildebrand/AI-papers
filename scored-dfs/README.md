# Choosing a depth-first search for graphic TSP

Research question and direction by Robert Hildebrand. OpenAI Codex wrote the draft and developed the proposed proofs.

[Paper](main.pdf) · [LaTeX with TikZ figures](main.tex) · [BibTeX](citation.bib)

## Reading the result

Pages 2–3 explain how degree and connectivity constrain the graph. They illustrate one DFS choice, the two three-edge cuts that require corrections and the alternating payments on paths. For k = 4 the full-class coefficient is 69/52. This improves GST’s 4/3 by 1/156, a relative reduction of about 0.481%. Page 1 lists the gain over 4/3 for each full-class certificate. The earlier 9/7 guarantee for the 4-regular subclass is stronger on that subclass. The [unrestricted bound](../graphic-tsp/main.pdf) has a separate proof.

## Verification

[ScoredDFS.lean](ScoredDFS.lean) checks nine integer certificates by kernel evaluation. These cover the full class for k from 4 through 8 and the regular class for k from 5 through 8. The graph arguments, the formula for arbitrary k and the application of the tour theorem remain outside the formalization and await independent review.

With elan and Lean 4.34.0-rc2 installed, run these commands from this directory.

~~~sh
lean ScoredDFS.lean
python3 check_scored.py
~~~

The [Lean output](lean.log) lists the axiom dependencies. The [Python checks](check_scored.py) use standard-library exact arithmetic and deterministic test instances. The [test log](test.log) records their scope. Finite tests do not establish the general graph theorem.

To typeset the paper, run latexmk -pdf main.tex with TikZ installed.
