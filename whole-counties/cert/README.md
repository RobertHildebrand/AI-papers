# Checking the county objectives

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub.

Each result requires a feasible assignment and two lower bounds. All 140 primary bounds can be checked without a solver. [status.csv](status.csv) distinguishes the evidence for the second bound. These tests concern the reconstructed graph with the specified population limits. They do not certify identity to another block graph, the unrestricted reference optima, or legal compliance.

* **integer** means every retained choice is covered by integer arithmetic, an exhaustive search or a checked branch tree. The regional cases need a longer replay.
* **solver** means at least one remaining choice uses an independent CP-SAT infeasibility result. Every choice has either this evidence or an integer check.
* **prior** means some earlier bounds are still required. A pending choice is a gap in the independent audit. It does not imply a better plan exists. No timeout or feasible relaxation establishes a lower bound.

## Run from this directory

Use Python 3.12 with assertions on, NetworkX 3.4.2 and Clang or GCC with unsigned 128-bit integer support. Compile the programs in the indicated directories.

    c++ -std=c++17 -O3 ../regions/wide.cpp -o wide
    c++ -std=c++17 -O3 ../regions/hallcheck.cpp -o hallcheck
    python3 -B verify.py
    (cd ../regions && c++ -std=c++17 -O3 wide.cpp -o wide && c++ -std=c++17 -O3 hallcheck.cpp -o hallcheck && c++ -std=c++17 -O3 cover.cpp -o cover)
    python3 -B regional.py

The first check rebuilds the divided sets, compares them to candidates.json, checks their coverage by all 17 historical lists, checks the county intersections and replays the short integer arguments. It checks the classification against status.csv. For the long cases, regional.py reruns Florida at 22 directly for all 28 sets and both Kansas exact covers at 91 with the 92 control. It compares every output line against florida_all.txt and ../regions/kansas_counts.txt. Equivalently run verify.py --regional after compiling everything. The label “regional” in a quick run means these jobs are still required. To split the Florida computation, run panhandle.py --cert INDEX from ../regions for every distinct first field in florida_all.txt and concatenate in increasing index order. Florida indices here are the historical indices in ../four/sets/1.json.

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

## Independent solver repeats

With ortools 9.15.6755 installed, run python3 -B verify.py --solver to also repeat the listed CP-SAT exclusions. A separate run can use batch.py INPUT WORKERS, with space-separated case, zero-based choice, pooling percentage and seconds in each input row. repeats.csv records only successful exclusions needed for the audit. The linear model has bounded integer variables and integer coefficients, one worker per model and exact LP reasons enabled. The solver remains part of the trusted computation for these rows. A timeout at the replay limit makes the check fail. These are independent of the original Gurobi solves but share the mathematical relaxation. They are not branch files.
