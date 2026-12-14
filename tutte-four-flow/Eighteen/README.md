# Four-flows with at most eighteen odd vertices

Research direction by Robert Hildebrand. AI-generated working draft and proposed proof by OpenAI Codex, December 14, 2026. Independent review is pending. The general conjecture remains open in this work.

## Reproduction

Use Python 3.10 or later with assertions enabled. No additional packages are required.

    python3 verify18.py
    python3 cubic.py
    python3 audit_split.py

The first script enumerates the nine templates of the paper. Compare the output with counts.txt. The six labeled graphs are defined at the top of verify18.py. It tests their criticality, nonisomorphism and Petersen-minor witnesses. The output counts refer to labeled candidate records after removing exact duplicates per template.

The second script covers the cubic branch of the unrestricted one-split theorem. Compare with cubic.txt. The third checks all 1,204 noncubic witnesses in minors.json. Each witness is a list of deletion steps on the current simplified graph. After each step, leaves and parallel copies are removed and degree-two vertices suppressed. Each test ends with an explicit isomorphism to the Petersen graph.

The included witnesses were found with fast.cc and fastgen.py. To regenerate in a separate copy with a C++17 compiler, run

    g++ -std=c++17 -O3 fast.cc -o fast
    python3 fastgen.py
    python3 audit_split.py

The generator is optional. Verification uses the supplied JSON and Python alone. To rebuild the PDF run pdflatex main.tex three times.

## Review priorities

Check the path deletion lemma and the small-shore induction, then the translation of the three Petersen templates and six other expansion templates. The programs do not prove that the templates are exhaustive. The human-readable argument for coverage is in the paper. The code has no Lean certification. No priority or peer-review claim is made.
