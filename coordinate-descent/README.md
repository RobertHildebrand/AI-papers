# Random permutation coordinate descent with low-rank interactions

Robert Hildebrand · OpenAI Codex. AI-generated working draft, pending independent review.

Read main.pdf first. Theorems 1 and 3 are analytic. Theorem 1 requires a uniform lower frame bound and comparable diagonal entries, with no explicit dimension threshold. Theorem 2 uses the companion manuscript Permutation35.pdf and exact arithmetic. The unrestricted spectral comparison remains open here.

Run from this folder with Python 3.10+ in normal mode, NumPy for the numerical experiments, and the Lean toolchain indicated by lean-toolchain.

    python3 certify.py
    python3 audit.py
    lean Spike.lean
    python3 frame.py
    python3 check_frame.py
    cat certificates.tar.xz.?* > certificates.tar.xz
    tar xJf certificates.tar.xz
    (cd Study35 && sh check.sh)

The archive includes the earlier study's proof data and code. It omits the numerical optimizer snapshots and raw random-search traces, which are unnecessary for verification. Its discovery instructions refer to those optional intermediate files. The standalone probe.py is exploratory and writes example matrices in the current directory.

Lean checks the three integer rectangle covers for rank one. The analytic arguments, translation into integer tests, spectral reductions, and asymptotic results are not formalized. The companion has separate finite Lean checks described in its verification section. See rerun.log for the validation run. The exploratory frame calculation uses floating point and is cross-checked in dimension six against all 720 orders. To rebuild run pdflatex twice on main.tex and twice on Permutation35.tex.
