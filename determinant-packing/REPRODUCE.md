# Counting and computing integer hulls

Build the manuscript with `latexmk -pdf main.tex`. The TeX source is self-contained.
Section 4 gives the deterministic search algorithms and the fixed-dimensional projection method.
The flag algorithm for mixed inputs appears in Section 11.

## Exact pure integer reference code

Use Python 3.10+ and the shared Integer Set Library (isl). Tested with libisl 0.27 on macOS. Set ISL_LIBRARY to the absolute path of the shared library if automatic detection fails. Use the standard Python interpreter without -O for tests.

```
python3 hull.py < example.json
python3 test_hull.py
```

Input is a nonempty matrix A and matching b defining Ax <= b. Use JSON integers or quoted rational numbers such as "1/3". All coordinates are integer variables. The default method "project" excludes points admitting nonzero integral symmetric steps by an existential formula before enumeration. Method "scan" requires a bounded quotient and visits its integer points first.

For a nonempty pointed instance take the convex hull of vertices and add the cone defined by recession_A times a direction <= 0. For lineality use generators instead of vertices and add that same cone. The free directions are already included. Empty instances set empty to true. The irreducibles list includes vertices and may include additional lattice points. Example input gives the vertices (0,3) and (3,0) plus the nonnegative orthant.

This small reference program uses exact isl projection and finite pairwise exposure tests. It does not implement the paper's objective search, ellipsoid separation, Barvinok-Woods generating functions or mixed-integer algorithms. Its running time is not covered by the theoretical bounds. The Presburger sets and pairwise systems may be expensive. Tests compare both methods against independent midpoint and monotone-chain computations on 100 small random planar inputs, plus eight special cases including a box with side length 10^12.

## Additional checks

Run python3 on check29.py, check_parity.py, check_weights.py and check_pell.py. The weight file must be beside the script. These four checks use the standard library. make_weights.py is an optional numerical search using SciPy. The packaged certificate is verified with exact rational arithmetic.

The lean subdirectory contains the earlier formal proof of Theorem 1. See lean/README.md. No other theorem or algorithm is covered by that proof. Independent review and priority checks remain pending.

The revised manuscript compares earlier enumeration methods in Section 4.7. The conditional refinements in Sections 4.4 and 4.5 are theoretical only.
