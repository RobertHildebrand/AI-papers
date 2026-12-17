# Counting and computing integer hulls

Build the manuscript with `latexmk -pdf main.tex`. Keep the section files beside main.tex. The source uses pdfLaTeX, TikZ, PGFPlots 1.18, caption and float. Section 7 treats deterministic enumeration and Appendix C sampling.

## Exact pure integer reference code

Use Python 3.10+ and the shared Integer Set Library (isl). Tested with libisl 0.27 on macOS. Set ISL_LIBRARY to the absolute path of the shared library if automatic detection fails. Use the standard Python interpreter without -O for tests.

```
python3 hull.py < example.json
python3 test_hull.py
```

Input is a nonempty matrix A and matching b defining Ax <= b. Use JSON integers or quoted rational numbers such as "1/3". All coordinates are integer variables. The default method "project" excludes points admitting nonzero integral symmetric steps by an existential formula before enumeration. Method "scan" requires a bounded quotient and visits its integer points first.

For a nonempty pointed instance take the convex hull of vertices and add the cone defined by recession_A times a direction <= 0. For lineality use generators instead of vertices and add that same cone. The free directions are already included. Empty instances set empty to true. The irreducibles list includes vertices and may include additional lattice points. Example input gives the vertices (0,3) and (3,0) plus the nonnegative orthant.

This small reference program uses exact isl projection and finite pairwise exposure tests. It does not implement the paper's objective search, ellipsoid separation, Barvinok-Woods generating functions or mixed-integer algorithms. Its running time is not covered by the theoretical bounds. The Presburger sets and pairwise systems may be expensive. Tests compare both methods against independent midpoint and monotone-chain computations on 100 small random planar inputs, plus eight special cases including a box with side length 10^12.

## Checks

Run the following from the directory containing main.tex.

```sh
bash check-all.sh
(cd lean && bash verify.sh)
```

The first command runs the exact rational checks and the implementation tests. Only test_hull.py requires isl. See checks.log for the recorded output. The second command uses the pinned Lean and Mathlib versions. The local cached-package option is documented in lean/README.md.

- check.py reads giant.txt, which contains triples of trapezoid parameters and integer weight numerators with denominator 10^12. It checks the 2,584 inequalities, tail, short-order weights and Fourier estimates. Comparisons use rational arithmetic. Printed decimals are approximate. The optional search giant.py needs NumPy and SciPy and writes candidate.txt separately.
- check_radial.py checks the uniform bounds for dimensions 2 through 99 and the dimension-26 squared ratio. The latter certifies an expectation. No particular check matrix is needed.
- check_layers.py exhausts 1,536 matrices in two small groups and checks the rank and exposure calculations.
- check_parity.py and check29.py check the independent and cyclic examples in Appendix A.
- plot_values.py regenerates constants.csv for Figure 3. Coordinates rounded to six decimals are embedded in dimension-plot.tex.

## Additional arithmetic check

Run python3 crosscheck.py from this directory. It uses dynamic programming to recompute the 175,712 separated sums, compares them to the closed formula, checks coverage with rational arithmetic and recomputes the dimension-26 multiplier by choosing the two-bit coordinates first. The radial maxima are floating-point diagnostics. See crosscheck.log for sample output.
