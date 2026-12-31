# Component enumeration and fixed contact counts

Results.csv and Plans.zip here are the **input** snapshot after Texas. The current release is in [data](../data/). Run the commands below in this directory with assertions enabled. County numbers are zero-based indices into each state's ordered list in ../four/reference.json. The candidate lists and prior bounds are in ../four/sets and ../four/bounds.json. See [four](../four/) for how those screens were generated. The historical Florida runs used those earlier screens. The [independent audit](../cert/) checks coverage and bypasses their numerical bounds with `python3 -B panhandle.py --cert` at 22 on all 28 independently retained sets.

## Congress

Compile with Clang or GCC with 128-bit integer support. The enumeration is specific to positive county populations and disjoint district-count windows, checked in the driver.

    c++ -std=c++17 -O3 wide.cpp -o wide
    python3 -B replay.py
    c++ -std=c++17 -O3 alt.cpp -o alt
    python3 -B replay.py --alt

The default run uses only Python's standard library and the compiled code. It tests California at 41 and Florida at 20. The alternate program reverses numbering, generates connected sets directly on the remainder and postpones path checks to valid.py. It can be much slower. Each output row gives case, divided-set index, split cutoff, number of components, rows sent to the final Python test and rows surviving. Equal-size final parts can occur in either order. Counts refer to search rows.

    c++ -std=c++17 -O3 hallcheck.cpp -o hallcheck
    python3 -B replay.py --support

This tests Florida at 21. It uses the same wide binary, NetworkX and the integer support checker. The driver deletes edges between incompatible whole counties. Each surviving partition must pass support tests in every part. The file counts.txt records the default and support runs. The checker also tests graph bridges. If a bridge touches a whole county then only one district can cross it. On a side of population p with whole endpoint of weight w (use zero at an anchor), at most floor((p-w)/L) districts stay entirely on that side. Hence the crossing district needs at least max(w,p-U floor((p-w)/L)) people from the side. The sum from both ends cannot exceed U. This is an optional additional filter before the support solver.

## Florida at 22

    python3 -B panhandle.py

This uses wide and hallcheck above. Pass one or more divided-set indices to distribute the work. The ten indices are 4, 29, 43, 44, 51, 55, 101, 157, 198 and 212. The code checks the western separator and enumerates all eight possible extensions. The file florida_counts.txt gives the divided-set index, extra western counties beyond Jefferson and the 15 western counties, residual component count, candidate rows and survivors. There are 37,218 candidate rows with five residual components and 2,419 with six. No larger count contributes a row.

The integer checker returns 0 for exhaustion, 1 for a surviving relaxation and 2 on a resource limit. Only 0 rules out a component by enumeration. A limit never certifies infeasibility. For the numerical version, use python3 -B panhandle.py --mip with gurobipy and a suitable license. The numerical model even permits pure districts in a component with anchors. It only uses a solver infeasibility result to reject a component after the elementary checks. A timeout without a solution stops that replay. Both versions reuse the earlier screens. These computational proofs are not Lean formalizations.

To reconstruct the California plan from the winning partition, use a working copy of ../four with the kernel, inputs and results and retry directories specified in its README. From that directory run `python3 ../regions/construct.py`. The replay consumes the 808 random ranking draws from the original search, then passes the chosen ten groups to the block constructor. Implementations and iteration order can change outcomes. To recover the archived plan exactly, use [the block assignments](../atlas/assignments/CA.zip) or ../data/Plans.zip. Use the parent check_plans.py for graph verification.

The long Brevard experiment uses a copy of four with the two Python files from long/ overlaid. Run `python3 branch.py j` separately for j equal to 0, 1 and 2. Each call has a 21,600-second solver limit with four threads. These branches concern only the earlier cutoff of 19 on set 212. All three finished on TinkerCliffs (Slurm array 10026138), returning infeasible with bound 20. Solver times were 2290.60, 793.26 and 1009.54 seconds for branches 0, 1 and 2. Elapsed job times were 38m17s, 13m19s and 16m55s. The component proof also excludes 19 independently.

## Kansas House

    python3 -B kansas_exact.py

This uses integer arithmetic, NetworkX and the Python standard library. No commercial solver is needed for this stage. For the second exact-cover implementation run

    c++ -std=c++17 -O3 cover.cpp -o cover
    python3 -B kansas_exact.py --both

Each line of kansas_counts.txt gives the divided-set index, the two branch choices, number of component rows, number of failed Python states and whether a cover exists. All 32 are false at 91. The last test builds the 92-split contact vector from the published assignments and checks that every incumbent component appears and an exact cover exists. The two search implementations share the same row lists. They index the resource by district count and excess population respectively.

### Earlier restricted experiments

    python3 -B kansas.py
    python3 -B kansas.py --free

The first command solves 32 restricted tests. It retains incumbent districts of at least five counties that avoid the proposed divided set. For each district support, a county of population p with d contacts must contribute at least max(0,p-(d-1)U). The program aggregates flow bounds over districts touching the same subset of divided counties. The second command removes the district restrictions and gives each relaxation 20 seconds. A feasible relaxation would require block construction. A timeout gives no new lower bound.
