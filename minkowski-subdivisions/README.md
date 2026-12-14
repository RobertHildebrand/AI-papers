# Polyhedral subdivisions closed under Minkowski addition

Robert Hildebrand · AI-assisted working draft · December 2026

[Research paper](main.pdf) · [Illustrated edition](illustrated.pdf) · [LaTeX](main.tex) · [Lean sources](lean/) · [Verification coverage](lean/Coverage.md)

Which face-to-face tilings of real space by bounded polytopes have the property that adding any two cells gives a union of cells? Up to a linear change of coordinates, the factors are integer intervals and standard planar triangles. The paper also studies projections in the infinite group problem and coordinate denominators in the extended braid arrangement.

The illustrated edition includes the complete paper with additional explanations. ChatGPT assisted with revisions, proof development and partial Lean verification. This draft awaits independent review. The [coverage report](lean/Coverage.md) records the geometric assumptions and the outstanding proof obligations.

## Reproduction

Run pdfLaTeX twice on [main.tex](main.tex) and twice on [illustrated.tex](illustrated.tex) in this directory. Both editions use the same theorem and proof text.

Run `python3 check.py` to reproduce the exact examples for Sections 4 and 5 and compare with [checks.txt](checks.txt). These finite examples supplement the mathematical proofs.

Follow the [Lean build instructions](lean/README.md) for the separate formal verification. The [audit transcript](lean/verification.txt) includes the axiom dependencies of each public theorem.

## Citation

[Download BibTeX](citation.bib)

```bibtex
@unpublished{HildebrandMinkowski2026,
  author = {Hildebrand, Robert},
  title = {Polyhedral subdivisions closed under {Minkowski} addition},
  year = {2026},
  note = {AI-assisted working draft with partial Lean 4 formalization},
  url = {https://github.com/RobertHildebrand/AI-papers/tree/main/minkowski-subdivisions}
}
```
