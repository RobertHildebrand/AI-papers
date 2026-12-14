# A hierarchy of binary quotient group cuts

[Paper](main.pdf) · [LaTeX](main.tex) · [Exact checks](check_quotients.py) · [BibTeX](citation.bib)

This AI-generated research note studies how much separation strength is lost when a binary group cut must factor through a quotient of dimension at most $k$. The first three levels have the same optimum. One family improves strictly at every level from four onward.

The note proves upper and lower bounds for the worst-case ratio of normalized cut left sides. Matching bounds for general growing $k$ remain open. The proofs have not been independently reviewed.

## Reproduction

Run `python3 check_quotients.py` with assertions enabled. The script uses only the standard library. It enumerates quotient kernels in dimensions 3 through 6, checks the candidate lengths and costs from Theorem 2, and verifies the entropy estimates by integer arithmetic. The proof of optimality uses the averaging argument in the paper.

Build the paper with `pdflatex main.tex` twice.

## Citation

A hierarchy of binary quotient group cuts. AI-papers repository, December 13, 2026. AI-generated working draft.

```bibtex
@misc{AIpapers:BinaryQuotientCuts:2026,
  key = {Binary quotient group cuts},
  title = {{A hierarchy of binary quotient group cuts}},
  howpublished = {AI-papers repository preprint},
  year = {2026},
  month = dec,
  url = {https://github.com/RobertHildebrand/AI-papers/tree/main/binary-quotient-cuts},
  note = {AI-generated working draft dated December 13, 2026. Not independently reviewed.}
}
```
