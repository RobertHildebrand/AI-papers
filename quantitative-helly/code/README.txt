Midpoint triples and quantitative Helly numbers
Use Python 3.8+ from this directory. No external libraries needed for these commands.
python3 parity.py       # upper bounds, rows n=2..7, columns k=5..9
python3 verify.py       # exact checks of five polytopes using normals.json
python3 bounds.py 4 6   # c(4,6) = 40
python3 bounds.py 5 7   # 77 <= c(5,7) <= 83

The calculator relies on the paper's proofs, published small cases and certified
witnesses. An interval need not be tight. For k>9 the residue enumeration is
skipped. The volume upper bound is skipped when k<2^n because it cannot help.
Planar values through k=9 are from Averkov et al., Fig. 3 in arXiv:1602.07839v1.

Optional: python3 verify.py --build regenerates normals.json using SciPy and
NumPy. The certificate can vary. Every separation is rechecked by integer
arithmetic. The unmodified witness lists and normals suffice for verification.

Volume revision (Sections 8-10 of ../main.pdf)
The calculator uses Theorem 5 with an integer root and Theorem 6 with two grid scales.
The optional script check_columns.py tests the formula by explicitly counting
the integer points strictly between the endpoints of small columns.
The tests check implementation details. They do not prove the general theorems.
