# Counting and computing integer hulls

Robert Hildebrand · OpenAI Codex  
AI-generated working draft, December 17, 2026. Independent review and priority checks remain open.

[Paper](main.pdf) · [LaTeX](main.tex) · [Reproduction](REPRODUCE.md) · [Lean](lean/README.md) · [Citation](citation.bib)

[Detailed proof status for all 25 numbered results](lean/COVERAGE.md)

Theorem 1 summarizes the main results. The triangle in the introduction explains why a search for irreducible points needs a separate vertex test. For unbounded pointed input the output retains the recession cone in inequality form.

| Location | Subject | Verification |
| --- | --- | --- |
| Theorem 2 | Elementary determinant bound, including real right-hand sides | Lean |
| Theorem 3 | Weighted packing using either Kuperberg or symmetric Mahler | Lean proves the dimension-one case and derives both exact determinant coefficients assuming three geometric inequalities. Lean proves the reflected-hull inequality. The numerical estimates remain external. |
| Theorems 4–5 | Dimension dependence and a bounded example in dimension 26 | Written proof, Lean arithmetic for dimension 26 |
| Lemmas 6–8 | Lower-bound constructions | Lean checks the grid support and chain system, layered exposure and the occupancy argument. Global construction and probability estimates are partial. |
| Theorem 9 | Group corner growth rates and upper base below 1.679731 | Lean proves the binary-group bound and vertex characterization. Other orders and the limiting results are partial. |
| Theorem 10 | Full weighted fiber and finite truncation | Lean for arbitrary enclosing dyadic boxes |
| Theorems 11–13 | Transfer to polyhedra and exact restricted limits | Written proof, Lean aggregation and threshold steps |
| Theorems 14 and 21 | Deterministic listing and vertex labels | Lean checks the finite-set projection and pruning tests. The sharper bit estimate assumes fast feasibility |
| Section 8 | Convex sets, volume and balls | Lean proves Lemma 24 and Theorem 25. The counting arguments remain partial. |
| Appendices A–D | Parity examples, Fourier estimates, sampling and verification | Scope described in Appendix D |

The two unrestricted limit questions in Section 9 remain open. The implementation in hull.py demonstrates exact projection and scanning. Its pairwise tests have different costs from the theoretical algorithms.

## Audit the selected declarations

Run `python3 lean/audit.py` to compare the recorded axiom report with the declarations selected in the source files. To repeat the build first, run `bash lean/verify.sh > lean/check.log 2>&1` from this directory. The log check supplements compilation. It does not check the correspondence between the Lean statements and the manuscript.
