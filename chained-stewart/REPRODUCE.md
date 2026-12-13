# Pose optimization and motion planning for chained Stewart platforms

Read Chain.pdf. To compile the complete LaTeX source run pdflatex Chain.tex twice here. All illustration dependencies are included. The video is in ladder/Gaits.mp4. The paper is an AI-generated research draft. Independent review of mathematical arguments, implementation and hardware assumptions is required.

## Verification and inputs

Run commands from the named subdirectory. Python calculations use Python 3 with assertions on. The numerical experiments use NumPy 2, SciPy, and Matplotlib for graphs. Use fresh folders for refits, which overwrite stored outputs. Local optima and timing can vary. A C++17 compiler, FFmpeg with libx264, Pillow and Arial or DejaVu Sans are needed for rendering.

### proofs (Sections 4–13 and Appendices A–D)

    sh run.sh
    python3 extended.py
    sh replay-new.sh
    python3 margins.py
    python3 planner.py

See replay.log for the captured run. Use optimized Apple Clang or a compatible compiler with ordinary IEEE binary64, round-to-nearest, gradual underflow, correctly rounded square root, no fast math and no contraction. Use a worker stack of at least 1 MiB, preferably more. CXX selects a compiler. An EXCLUDED threshold must have zero unresolved leaves. Known controls are supposed to return INCONCLUSIVE. This does not mean the incumbent was verified. The separate scaled integer scripts verify witnesses. Search and refinement scripts are optional and do not enter the certificates.

### reach and Walking-source.zip (Sections 14–16)

In reach run python3 check.py and python3 bounds.py. These diagnostics are ordinary floating point. The separate four-stage archive includes instructions, source, replay arrays and frame data. The original cut convention excludes the legs on a cut. The proofs use a distinct ideal geometry or the rounded anchor coordinates as indicated in the paper.

### ladder (Sections 17–21)

    python3 run.py
    python3 validate.py
    python3 family.py
    c++ -std=c++17 -O3 -shared -fPIC draw.cpp -o draw.so
    python3 movie.py

run.py prints plate mass ratio, shape ID (0 and 1 for the two arches, 2 for horizontal and 3 for vertical), fixture indices, peak leg N, maximum local moment N m and maximum fixture force N. A ratio of .65 is an extra sensitivity test. The rail calculations omit global translation common to all nodes in each sample because loads are invariant to that translation. movie.py restores the translation, verifies fixed supports and verifies continuity at joins. The rail fixtures are idealized, and geometry of brackets is omitted. family.py tests the endpoint shapes at lengths 6,10,...,38. The proof of the continuous bound is in Section 19.

gaits.csv contains time local to each mode, plate centers in metres, 36 signed forces in N and seven vertical fixture reactions in N. Modes 0, 1 and 2 are walking, crawling and climbing. There are no modeled transitions between these three tasks. The whole six-stage video uses 70% plate masses, centered 5 kg load, Earth gravity, and the common nodal convention. Simulation time is a presentation choice.

### lengths (Section 22)

For n in 4, 5, 6 and s in 1, -1, run python3 test.py n s and then python3 timed.py n s substituting numbers. For each sign with n=4 run python3 long.py 4 s to test 1.07 m. The first two commands refit and replace the trajectory parameters. The copies in ladder freeze the six-stage inputs used for the movie. fresh.py uses the local timed.py definitions to reproduce the mass sensitivity experiment. Logs with prefix t record the phase-adjusted fits. They list stage count, sign, mode, grid size, solver success, length, peak, moment, minimum and maximum length, minimum cone cosine, floor gap, relative diagonal and determinant minima.

### design (Sections 23–24)

Use the numerical steps python3 study.py, python3 -c "from study import grid;grid(10001,'dense.csv')", python3 analyze.py, python3 verify.py, python3 audit.py, python3 plots.py in this order. See the local README for column definitions. The associated standalone website and earlier article are separate deliverables. This directory includes their numerical dependencies and inputs only.

### Figures

From this root run python3 figures.py and python3 coverplot.py. The other two plots come from design/plots.py. Movie stills come from ladder/movie.py preview. The published figure files in this archive already suffice for the LaTeX build.
