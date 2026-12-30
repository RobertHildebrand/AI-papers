# Search record for the 52 open cases

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub.

The starting Results.csv and Plans.zip are the preceding release. Job 10019912 on Virginia Tech ARC used the code listed in source.arc.sha256. The original launcher is named launch.arc here. The only change in launch.sh is the archive name passed to the final checksum command. The corrected checksum of the returned archive was 5b10809518c0e3bafb4960677a7ffaa5377db46b39d5f3b445635c02b6e22214. Job 10019913 collected the results. To repeat a launch use a new directory with the inputs described in the parent README and no existing results folders. For local runs use the commands in the parent README instead.

Rows in ../data/Followup.json are keyed by case and run. The plans in ../data/Plans.zip are the best verified assignments. See ../data/Followup.csv for which runs contributed each endpoint. Timings include search and graph loading in deep.py. Layer construction and final checks can take the search past the nominal budget. Local runs are exploratory and use different budgets. Python 3.12, Gurobi with one solver thread and C++17 were used.

| Run key | Program | Zero-based indices among the 52 open cases | Budget |
|---|---|---|---|
| arc/results | deep.py | 0 through 51 | 360 s |
| retry | guarded.py | 39, 40, 49 | 180, 255, 255 s |
| results | regional0.py | 19, 10, 36 | 215 s |
| results | regional.py | 10, 38, 18, 49, 6, 5, 7, 34, 3, 4, 28, 40 | 72 s |
| polish | polish.py | 13, 20, 22, 39, 48, 9, 1, 11, 27, 45, 8, 14, 35, 37, 24, 47, 26, 23 | 32 s |
| packet | packet.py | 1, 13, 14, 11, 28, 18, 6, 3, 34, 46, 8, 10 | 65 s |
| quick | quick.py | 9, 13, 16, 17, 20, 22, 23, 26, 37, 39, 45, 48, 50, 11, 28, 27, 14, 40, 49 | 15 s per support model |
| follow | finalbound.py | see below | up to 60 s per model |

The ARC entries at indices 39, 40 and 49 are partial checkpoints. Their runs terminated on conversion of a nonfinite dual bound. The guarded solver ignores nonfinite bounds. Some local programs write the same path. Use fresh directories to preserve separate runs. The results key retains the last regional checkpoint and includes local pilot runs of deep.py on indices 0, 2 and 30. The two regional searches at index 10 yielded no improvement. Early returns without a bound or lift can leave no record.

For the extra proof runs each argument gives the index, cutoff, target lower bound and nominal time allowance. A run records a strengthened global bound only after covering every surviving set. Use replay_bounds.py to test the final improved bounds with a larger allowance.

    python3 finalbound.py 29,5,11,18 9,3,64,60 20,3,101,60 39,3,72,65
    python3 finalbound.py 17,4,81,80 50,4,78,60 22,3,117,75
    python3 finalbound.py 13,1,23,45 1,1,17,45 23,3,88,65 45,3,66,65
    python3 finalbound.py 9,2,63,80 37,2,65,65 11,1,88,65 50,2,77,55 23,2,87,65 22,2,117,65

A permanent mark in the regional heuristic is encoded by adding 50 million to a county population. The experimental encoding assumes state population below 50 million and total encoded mass below the signed 32-bit limit. This encoding affects only heuristics. Regional runs first search for clusters, then attempt a block partition. The packet heuristic randomly contracts adjacent whole counties with identical incumbent district sets and adjusts the contraction probability to manage the support count. Restricted searches supply no lower bounds.

The alternate pass (alternate.py, indices 1, 28 and 34, 85 seconds each) sets the improvement threshold at the existing lower bound and changes the seed and initial contraction rate. It writes a result only if the target is met. Create an alternate directory before running it.
Additional Nebraska Senate trials used diversify.py with seeds 117, 219 and 933, each with a 55 second allowance and an output directory named after the seed.

The file replay.log records a fresh solve of all eleven strengthened lower bounds with objective at most the reported lower endpoint minus one. Each IP line gives column count, cutoff, relaxation flag, solver status, resulting lower bound, incumbent objective or dash, returned support count and solver runtime. Status 3 denotes infeasibility. Each confirmation gives case, number of surviving sets and lower endpoint. This repeats the solver proof with a different seed. It is not a formal certificate.
