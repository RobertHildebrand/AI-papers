# Checking the county objectives

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub.

Both objectives have solver-free checks in all 140 cases. [Download the lower-bound replay kit](proofs.zip) and work in its `cert` directory. The block assignments, original graph inputs, optional solver models and proof search code are separate from the kit.

## Replay the 30 new certificates

Use Python 3.12 with assertions enabled and a C++17 compiler. No third-party Python package or optimizer is needed for this step. From the extracted `cert` directory run

    c++ -O3 -std=c++17 components.cpp -o components
    python3 -BS portable.py

The expected result is **Verified 272 exclusions in 30 instances**. [portable.csv](portable.csv) links every zero-based choice to its evidence. The 270 compressed JSON proofs have 23,837 leaves in total. The two California Senate choices use 22 fixed-contact enumerations. Run the full check below to also establish that the candidate sets cover all possibilities.

Each result requires a feasible assignment and two lower bounds. All 140 primary bounds can be checked without a solver. [status.csv](status.csv) distinguishes the evidence for the second bound. These tests concern the reconstructed graph with the specified population limits. They do not certify identity to another block graph, the unrestricted reference optima, or legal compliance.

* **integer** means every retained choice is covered by integer arithmetic, an exhaustive search or a checked branch tree. The regional cases need a longer replay.
* **cuts** uses [translated population inequalities and modular cuts](../main.pdf#page=38). Each file specifies the initial anchor group size, whether to propagate bounds, an ordered cut list and a branch tree. The translated column in the CSV excludes the initial rows from cuts.py. A translated record gives anchor indices, whole counties and a signed scale. A modular record gives a modulus, integer row multipliers, upper-bound shifts and a coefficient scale. The checker derives the rows from scratch. No solver basis or tolerance enters verification.
* **components** exhausts possible incidence components with fixed contact counts. For each California Senate choice the first line of components.txt uses −1 for no extra contact. Subsequent lines identify the county receiving the sole extra contact. The last two columns count uncached search states and connected-set generation calls. A memoization limit only prevents storing additional failures.

## Run from this directory

Use Python 3.12 with assertions on, NetworkX 3.4.2 and Clang or GCC with unsigned 128-bit integer support. Compile the programs in the indicated directories.

    c++ -std=c++17 -O3 ../regions/wide.cpp -o wide
    c++ -std=c++17 -O3 ../regions/hallcheck.cpp -o hallcheck
    c++ -std=c++17 -O3 pivot.cpp -o pivot
    c++ -std=c++17 -O3 components.cpp -o components
    python3 -B verify.py
    (cd ../regions && c++ -std=c++17 -O3 wide.cpp -o wide && c++ -std=c++17 -O3 hallcheck.cpp -o hallcheck && c++ -std=c++17 -O3 cover.cpp -o cover)
    python3 -B regional.py

The first check rebuilds the divided sets, compares them to candidates.json, checks their coverage by all 17 historical lists, checks the county intersections and replays the integer arguments including all 272 new exclusions. It checks the classification against status.csv. For the long cases, regional.py reruns Florida at 22 directly for all 28 sets and both Kansas exact covers at 91 with the 92 control. It compares every output line against florida_all.txt and ../regions/kansas_counts.txt. Equivalently run verify.py --regional after compiling everything. The label “regional” in a quick run means these jobs are still required. To split the Florida computation, run panhandle.py --cert INDEX from ../regions for every distinct first field in florida_all.txt and concatenate in increasing index order. Florida indices here are the historical indices in ../four/sets/1.json.

Check the upper bounds and inputs separately. Follow [the graph reconstruction instructions](../README.md). If the PL ZIPs and packed directory are in the parent directory, run

    python3 -B blocks.py ..

The traversal uses union--find on same-label edges. It verifies label hashes, the block order hash, district counts and population limits, both scores, the actual divided set and all projected county edges and populations. This step requires the underlying block inputs. The machine-readable scores in blocks.txt use case, number of blocks, number of edges, minimum and maximum district population, whole counties and splits. Raw Data Hub files are excluded.

## Why the integer checks work

The proof of the divided-set recursion is in the paper. County indices start at zero in ascending Census code order. A capped search in choices.py retains the candidate. The cuts listed in primary.py are checked by enumerating all groupings of each separator. A district meeting a whole county below the lower population threshold must leave it. If there is just one feasible exit and it is whole, those counties travel together. Summing the populations forced to each such neighbor proves the additional unique-exit exclusions. The archived lists are read for comparison only.

Each split test asks for at most one fewer split than the verified plan. The checker derives all contact ranges from populations and the cutoff. Let d be a county's contact count and U the district upper limit. Its contribution to any one district is at least max(0, population − (d−1)U).

* **capacity** applies population, contact and incidence bounds. There must be at least as many incidences as districts. local.py can enumerate the contact counts up to the cutoff. It deletes edges when the two minimum contributions exceed U, contracts a forced whole leaf into its only whole neighbor, and checks component counts. If reachable whole population is too small and just one divided county is reachable, the whole county consumes capacity in that anchor's districts.
* **forced** enumerates pure districts in the reduced graph. If an anchor cannot reach another by a path within U, its districts together form a connected group with population between dL and dU. Try every such group. A cutoff without a contradiction cannot reject a choice.
* **fixed** uses the same reasoning, then checks any remaining fixed contact patterns by branch trees. Enumerate every connected support with minimum contribution at most U. Pure districts must also attain L. Pool residual demands by the set of divided counties in a support and require each anchor to distribute its uncharged population. Actual block populations provide these flows. Empty proof lists require all patterns to have been excluded combinatorially.
* **tree** reconstructs the fragment model from the paper in linear.py. A pooled choice contracts each connected group of at least two whole counties with individual population at most pct percent of U. Treat the group as a temporary anchor with at most one contact per original county. It contributes no splits to the cutoff. Each plan maps to integer values in the relaxation. A filename gives the case, zero-based choice in candidates.json and optional pooling percentage (default zero).
* **cover** uses partition.py for Maryland Congress, counting a component with q districts at a cost of at least q−1 and at least its county capacity bound. Its population cannot exceed (1 + total spare splits + component capacity bound) times U. The generator budgets even the negative population adjustments of counties outside a partial row. Other cover cases use congress.py with disjoint population windows, component search and integer support tests. A support search limit cannot reject a row.
* **arithmetic** reruns the Illinois congressional argument in ../tree/integer.py. **regional** uses the longer checks above.

Each xz branch file contains a JSON tree. An internal [i,t,left,right] covers variable i at most t and at least t+1. Each leaf lists nonnegative multipliers by zero-based row index. All rows have sense ≤. The checker multiplies, adds and minimizes over that node's box, requiring a strict contradiction with arbitrary-precision integers. Gurobi 12 proposed branches and multipliers using derive.py and strong.py. The verifier imports neither Gurobi nor its results as trusted bounds.

## The last five cases

The five cases have 70 surviving choices in total. See the [component model](../main.pdf#page=10), [five results](../main.pdf#page=23) and [North Carolina proof](../main.pdf#page=32).

* North Carolina Congress has one choice. Run `python3 -B pivot.py` after compiling pivot.cpp. The population argument excludes a shared district. The program exhausts connected groups for the two pairs and for single districts. Truncation skips a possible pivot, never a necessary row. Incomplete anchor lists are fatal. The expected output is `NC_CD excluded 1175`.
* California Senate uses the enumeration above on choices 5 and 7. The earlier solver check used clusters.py. The other six use fragment flows. In the component model a root can only serve counties no earlier in the ordering. The code allows a superset of paths during preliminary screening. The final flow constraints remove edges between whole counties whose combined population exceeds U.
* Illinois House and choices 37 and 53 in North Carolina House use prune.py. If selecting a row would make another whole county impossible to cover disjointly, remove that row and repeat. The other 54 North Carolina House choices use the original fragment flow model.
* All four Missouri House choices use the fragment flow model. No new geographic restriction is imposed.

[The 69 solver runs](five.csv) list the cutoff, number of integer variables, number of inequalities, SHA-256 of the canonical bounds and rows, and returned status. Each digest identifies the exact tested model. It cannot establish infeasibility on its own. The quick check above reconstructs the models and checks these digests. It reads the archived solver statuses. To rerun the solves, install OR-Tools 9.15.6755 and use one of the following commands from this folder.

    python3 -B verify.py --five
    python3 -B replay.py 9 > rerun.csv
    diff five.csv rerun.csv

The first command runs the solver models in sequence. The second uses nine processes and can be used with fewer by changing the argument. Each run uses one solver worker except for the two filtered North Carolina branches, which use four. Parallel search times can vary. Model hashes use Python 3.12 and integer county indices in the supplied order. A mismatch calls for inspection before accepting a rerun.

## Optional proof search

The repository includes a search driver. The replay kit omits the generator. For example, from this directory in the repository run `python3 -B dynamic.py GA_SH 6 60 2 trial.xz` with Gurobi 12.0.3 and its matching native library. Set GRB_LIB to that library path. The arguments are case, choice, time budget in seconds, initial group size and a new output file. The driver uses the Gurobi 12 Python model capsule and C basis routines. Search configurations varied across the archive. New trees can differ or time out. Check the published files with portable.py.

## Optional independent solver repeats

Run `python3 -B verify.py --solver` to repeat all 272 listed exclusions. Add `--regional` after compiling the regional programs to include the long integer replays. Run the block checks separately as described above. The alternative `python3 -B replay.py 9 --all` writes solver model records for the full suite to standard output.

[repeats.csv](repeats.csv) gives the case, zero-based candidate index, pooling percentage (blank for the component model), formulation and worker count. A solver replay must return INFEASIBLE within 1,800 seconds per model. A feasible relaxation or timeout fails the check. The models have integer bounds and coefficients. CP-SAT uses exact LP reasons, but the solver remains part of the trusted computation. A successful solve is independent of the original Gurobi computation and can share the same mathematical relaxation. These records are not proof trees.

## Positive control at the attained budget

Run `python3 -B control.py --all > positive.csv` and `diff controls.csv positive.csv`. For every published plan the program constructs a complete integer assignment for the component model at the plan's actual split count. It checks every bound and inequality and recomputes the incidence graph's component count and cycle rank. All 140 published assignments have cycle rank zero. The exclusion models never require this property.

## Check the final five with another optimizer

Download [69 integer models in LP format](models.zip). Each file is a feasibility problem with objective zero. File names use the case key and zero-based candidate index from [five.csv](five.csv). Retain all integer declarations. Each model asks whether the indicated necessary conditions could hold at one split below the plan. The expected outcome for each is infeasible. North Carolina Congress uses the separate integer enumeration above.

To rebuild the archive run `python3 -B export.py rebuilt.zip`. Use `--all` to include all 272 solver models. The optional `--test` switch requires gurobipy and reads each exported model back to compare every coefficient, bound, variable type, sense and right-hand side. We ran this round trip on the 69 files. It checks conversion only. The infeasibility runs in five.csv use CP-SAT.
