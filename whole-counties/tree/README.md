# Tree bounds and block searches

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub.

Results.csv and Plans.zip here are the 123-case release used as input. The parent data directory contains the new final files. Indices 0 through 16 follow the rows of Results.csv with positive gap. The entries of sets/i.json are candidate divided sets in zero-based ascending county FIPS order. The order of these entries defines the branch index. County adjacency and population are in reference.json. No raw block inputs are included.

## Checking results

From this folder, use Python 3.12 with assertions enabled, NetworkX and a licensed Gurobi installation for optimization. The Illinois arithmetic test needs only the Python standard library.

    python3 integer.py
    python3 replay.py IA_SH NE_SS
    python3 replay.py

The last command attempts every improved lower bound, including the 120 Georgia House alternatives. The replay can take hours on one processor. It reconstructs candidate sets, then tests the new lower bound minus one or uses the original incumbent cutoff in the pooled case. If a replay cannot certify the target within 900 seconds per model, it raises an error. Solver replay uses the same mathematical models. Independent block traversal is described in the parent README.

The file ../data/Tree.csv lists old and new intervals. In ../data/Tree.json each entry pairs a lower bound with a source in candidate order. The minimum over candidates gives the case bound. A prior entry retains the old global bound. ARC and local use flow.py. Tight uses tight.py with additional witness capacities. Pool uses pool.py and the percentage in the source field. Integer uses the Illinois argument. Where multiple methods tie we retain the first, so the source list is not a list of all runs.

## Computation

ARC Slurm array 10020621 contained 65 tasks with a nominal 480 seconds each, 40 concurrent at most. Its collector was 10020622. The returned archive had SHA-256 7a4bf9e98178ad927892e87d1e7bdd9d9b9afc41ad5cb943978c35b9f328ff7e. The portable summary tasks.csv records elapsed seconds including loading. The file branches.csv records completed conditional bounds. The filtered runs.log records model statuses and candidate scores from the array and selected local runs. A trial LIFT line is provisional. Only a verified block assignment can enter the final table.

To reproduce the array, use a fresh copy and check source.sha256. Follow the parent README for graph inputs. Put the packed directory and state ZIPs in the parent of the run folder. Adapt the allocation and module names in copies of the scripts for your cluster and regenerate the manifest with pack.sh before launching. The scripts retain the original module versions and task order. For a single local task, link those inputs into the working folder and run the following commands.

    mkdir results
    c++ -std=c++17 -O3 -shared -fPIC contact.cpp -o kernel.so
    python3 wave.py 0 auto 480
    python3 wave.py 39 auto 480
    python3 illinois.py

Tasks 0 through 38 bound separate subsets of candidates. Tasks 39 through 64 try to improve the incumbent, with two seeds per case. The task index determines the mode. A truncated enumeration or a model restricted by random incumbent contractions cannot supply a global bound. The Illinois search considered mixed regions containing Cook, DuPage, Lake and Will plus other counties, tested pure districts outside, and balanced the resulting region. The script illinois.py retains the successful region and the six pure districts for a direct repeat of the balance step. Timing and solver ties can change the output.

Local runs included 90-second flow solves on cases 3, 7, 8, 9, 12 and 16. For these preliminary solves runflow.py enumerates candidates without the extra separator filters. Only matching sets contribute. Additional witness-capacity tests allowed 300 seconds per branch on cases 9, 12 and 15. Georgia branches 42, 71, 100, 101, 23 and 24 had 280 seconds each after the ARC timeout. The Nebraska proof pooled at 10 percent and ran within a 12-second allowance. Additional exploratory pooling used other percentages, and ilhouse.py tested a cutoff of 88 on Illinois House. Time limits do not themselves prove infeasibility.

    python3 prepare.py 3 7 8 9 12 16
    mkdir proof tight pool
    python3 runflow.py 3 7 8 9 12 16
    python3 strengthen.py 9 12 15
    python3 ga.py 42 71 100 101 23 24
    python3 pool.py 10

Run these in a copy because prepare.py writes candidate files. A branch rejected by separator tests need not reappear in the final files. All 17 recorded candidate lists were regenerated and compared before publication.
