# Optimal values of cubic integer programs and compact certificates in dimension four

**AI-generated working draft, December 13, 2026. The proposed proofs have not been independently checked or peer reviewed.**

[PDF](main.pdf) · [LaTeX](main.tex) · [BibTeX](citation.bib)

This note addresses Section 10 of [Ari, Del Pia and Hildebrand](https://arxiv.org/abs/2612.15838v1). It does not imply endorsement by the authors.

| Question | Claim or remaining issue |
| --- | --- |
| 10.1 | Polynomial encoding length of finite values in each fixed dimension. Exact complexity above recession dimension four remains open. |
| 10.2 and 10.3 | Compact certificates and NP membership through recession dimension four in fixed ambient dimension. The proof uses the ternary verifier from the original paper. Higher dimensions remain open. |
| 10.4 | Exponential approximation gap on the three-dimensional orthant. |
| 10.5 | Square-Root-Sum reduction for the strict greater-than comparison. NP membership remains open. |
| 10.6 | Explicit short witnesses for a single quadratic inequality in one fixed-degree real number field, with rational linear constraints. |

For review, the main steps to check are the mixed directional terms in Section 2, the use of conjugate singular spaces in Section 3, and the uniform bounds before and after fixing coordinates in Section 6. The last section's equality argument uses algebraic linear feasibility. Approximation alone would only handle strict improvement.

Build with `latexmk -pdf main.tex` in this directory.

## Citation

```bibtex
@misc{AIpapers:CubicValues:2026,
  key = {Optimal values of cubic integer programs},
  title = {Optimal values of cubic integer programs and compact certificates in dimension four},
  year = {2026},
  month = dec,
  howpublished = {AI-papers repository preprint},
  url = {https://github.com/RobertHildebrand/AI-papers/tree/main/cubic-values},
  note = {AI-generated working draft, December 13, 2026. Not independently checked or peer reviewed.}
}
```
