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

December 14 revision (Sections 12–29)
Use Python 3.9 or newer, without -O. Run from this directory.
The principal checks require only the Python standard library.

python3 verify_helly.py
    Reconstructs the four witnesses in Section 17, checks strict exposures
    and all other points in the coordinate boxes with integer arithmetic.
    Requires cert9.json through cert12.json in the same directory.
python3 midpoint_quartets.py
    Enumerates the residue multisets for Section 20. Columns are n, k,
    the triple upper bound and the improved upper bound. Compare with
    verified-quartets.txt. The full run can take several minutes.
python3 energy_bounds.py
    Prints the integer bounds for balanced triples and weighted quartets.
    Optional arguments n and k restrict it to one pair.
python3 check_energy.py
python3 check_flatness.py
    Exact checks on example sets for Sections 21–22. The second script
    also compares the earlier width cutoff with the quartet cutoff.
python3 slicing.py
    Reproduces cutoffs.txt for Section 27. Columns are n, stopping dimension,
    previous log2 cutoff (floating-point comparison) and certified exponent.
    The last uses conservative logarithms and rational arithmetic.
python3 check_alternating.py
    Optional example test of Sections 12–13. Requires NumPy and SciPy.

bounds.py now also uses the alternating and projected constructions,
cube products, the energy upper bound and the stored quartet bounds.
It reads verified-quartets.txt relative to its own path. For k>9 it skips
live triple enumeration. See slicing.py for the separate asymptotic range
calculation. A sample check cannot establish an infinite family.
