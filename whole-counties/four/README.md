# Four-case follow-up

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub.

Results.csv and Plans.zip here contain the previous 136-case snapshot. The four open rows in file order are California Congress, Florida Congress, Kansas House and Texas House. Indices start at zero. The parent data directory contains the final results. All county indices are in ascending five-digit FIPS order.

## Texas

Run `python3 texas.py` from this directory for the independent arithmetic lower bound. To repeat the construction, compile the contact kernel with `g++ -O3 -std=c++17 -shared -fPIC contact.cpp -o kernel.so`, provide the PL archives and packed block inputs described in the parent README, create results and retry directories, and run `python3 neigh.py 3 103 240`. The successful local search took about 5.2 seconds. The same seed and limit were tried for the three other cases. Search results can depend on machine speed and solver version. The frozen assignment is in ../data/Plans.zip. The parent block checker needs no MIP solver.

## Florida

Run from a copy with NetworkX, gurobipy and the compiled kernel. Use `python3 prepare.py 1` to regenerate sets/1.json. The index in branches.csv is the zero-based position in that list. The list may include infeasible choices. The topology-only tests use the county data in reference.json. No raw block inputs are needed for them.

* The four workers p0 through p3 ran `python3 project.py j 4` with j from 0 to 3. This uses the tree relaxation after grouping selected northern counties. Each group may divide without contributing to the objective.
* ARC workers 0 through 18 used strong.py with a limit of 20 divided counties per support, exceeding the number of anchors including temporary ones. We enumerate every connected support, check for disjoint coverage and use population flows. Workers 19 through 23 used refined.py. The arguments are in job.sh. The other 16 workers ran core.py, a restricted search. Times in branches.csv are solver seconds for the individual models. Status 3 excludes all solutions below the incumbent, 2 indicates an optimal relaxation and 9 is a time limit. Only the lower bound from a relaxation is used.
* bounds.json gives the best lower bound for each choice in order. The minimum is the statewide lower bound. The uncontracted maps are checked independently. A projected solution alone does not certify feasibility.

The Slurm scripts assume the Virginia Tech environment and private inputs in the parent directory. Use a clean working copy. The checksum manifest covers the files uploaded for the array. The published table is cumulative across experiments.

Array 10022695 finished all 40 tasks. The 16 construction workers used nominal 460-second budgets and found no improvement. The 24 bound workers used 390 or 410 solver seconds each at most. Of the 226 candidates, 216 have lower bound 23, one has 22, six have 21, two have 20 and one has 19. Index 212 has optional divided counties 12071, 12103 and 12131. Its full support solve timed out. An additional local cutoff test at 19 also timed out after 220 solver seconds. The earlier valid lower bound remains in force.
