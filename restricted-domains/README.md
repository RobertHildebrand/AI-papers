# Critical regions on restricted parameter domains

Robert Hildebrand · OpenAI Codex  
AI-generated working draft, pending independent review · December 2026

[Paper](main.pdf) · [Two-minute video and transcript](https://roberthildebrand.github.io/AI-papers/restricted-domains/video.html) · [LaTeX](main.tex) · [BibTeX](citation.bib) · [Proof audit](Domains-Audit.md)

For an objective image with integer side counts $(n,n^2,n)$, the maximum number of critical regions grows as $\Theta(n^2)$ on the unit square. Requiring the second parameter to stay below the first reduces this to $\Theta(n^{5/3})$. Both parameters retain their full individual ranges. The extremum is over all feasible hulls selected from the available generators for the fixed map.

## Partial Lean verification

[Lean sources](lean/) use Lean and Mathlib 4.28.0. The cube and ordering estimates use an explicit Andrews premise. The general theorem takes auxiliary geometric data. Constructing the cone decomposition and elimination data from arbitrary rational inequalities remains a written proof. See [the detailed audit](Domains-Audit.md) and the appendix before citing the verification.

Run the following in the lean directory to check the supplied transcript and then compile the sources from scratch.

```sh
python3 check_audit.py replay.log
bash verify.sh > fresh.log 2>&1
python3 check_audit.py fresh.log
```

The supplied transcript was assembled incrementally. The checker covers 384 declarations in 148 modules. It checks the recorded types and axiom reports. Only the compilation step runs Lean.

## Reproducing the calculations

Run these commands from this directory with Python 3.11 or later.

```sh
python3 sector_score.py examples.json
python3 crosscheck.py
python3 check_order.py
python3 oracle.py
```

An input row lists the constant followed by coefficients of an affine function constrained to be nonnegative. Counts start with the offset. The calculator returns a rational value and a power. Taking the indicated root gives an order estimate. The small-instance oracle separately computes exact optima and rewrites oracle.json. Neither program has been formally verified.

The paper refers to three earlier working manuscripts by filename. The Lean modules used from those developments are included here. The earlier manuscripts are separate drafts.
