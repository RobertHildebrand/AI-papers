# Component enumeration and fixed contact counts

Results.csv and Plans.zip here are the **input** snapshot after Texas. The current release is in [data](../data/). Run the commands below in this directory with assertions enabled. County numbers are zero-based indices into each state's ordered list in ../four/reference.json. The candidate lists and prior bounds are in ../four/sets and ../four/bounds.json. See [four](../four/) for how those screens were generated. The Florida conclusions depend on the earlier screens covering all possible divided sets.

## Congress

Compile with Clang or GCC with 128-bit integer support. The enumeration is specific to positive county populations and disjoint district-count windows, checked in the driver.

    c++ -std=c++17 -O3 wide.cpp -o wide
    python3 -B replay.py
    c++ -std=c++17 -O3 alt.cpp -o alt
    python3 -B replay.py --alt

The default run uses only Python's standard library and the compiled code. It tests California at 41 and Florida at 20. The alternate program reverses numbering, generates connected sets directly on the remainder and postpones path checks to valid.py. It can be much slower. Each output row gives case, divided-set index, split cutoff, number of components, rows sent to the final Python test and rows surviving. Equal-size final parts can occur in either order. Counts refer to search rows.

    python3 -B replay.py --support

This tests Florida at 21. It uses the same wide binary, NetworkX and gurobipy with a suitable license. The driver deletes edges between incompatible whole counties. Each surviving partition must pass support tests in every part. The file counts.txt records the default and support runs. The checker also tests graph bridges. If a bridge touches a whole county then only one district can cross it. On a side of population p with whole endpoint of weight w (use zero at an anchor), at most floor((p-w)/L) districts stay entirely on that side. Hence the crossing district needs at least max(w,p-U floor((p-w)/L)) people from the side. The sum from both ends cannot exceed U. This is an optional additional filter before the support solver.

The support model relaxes connectivity within blocks. It permits pure districts even inside a component with anchors. Both relaxations weaken the test safely. An enumeration overflow skips that component. Only a solver infeasibility result excludes a component. A timeout without a solution aborts the check. The solver conclusions use floating point. The computation is not a formal proof.

To reconstruct the California plan from the winning partition, use a working copy of ../four with the kernel, inputs and results and retry directories specified in its README. From that directory run `python3 ../regions/construct.py`. The replay consumes the 808 random ranking draws from the original search, then passes the chosen ten groups to the block constructor. Implementations and iteration order can change outcomes. To recover the archived plan exactly, use [the block assignments](../atlas/assignments/CA.zip) or ../data/Plans.zip. Use the parent check_plans.py for graph verification.

The long Brevard experiment uses a copy of four with the two Python files from long/ overlaid. Run `python3 branch.py j` separately for j equal to 0, 1 and 2. Each call has a 21,600-second solver limit with four threads. These branches concern only the earlier cutoff of 19 on set 212. None of the new claims depends on their termination.

## Kansas House

    python3 -B kansas.py
    python3 -B kansas.py --free

The first command solves 32 restricted tests. It retains incumbent districts of at least five counties that avoid the proposed divided set. For each district support, a county of population p with d contacts must contribute at least max(0,p-(d-1)U). The program aggregates flow bounds over districts touching the same subset of divided counties. The second command removes the district restrictions and gives each relaxation 20 seconds. A feasible relaxation would require block construction. A timeout gives no new lower bound.
