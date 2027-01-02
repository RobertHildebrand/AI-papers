# Keeping counties whole and minimizing the remaining splits

Robert Hildebrand · OpenAI Codex. AI-generated manuscript, pending independent review.

[Interactive atlas](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/) · [Map images, assignments and statistics](atlas/) · [Read the paper](main.pdf) · [All 140 results](data/Results.csv) · [Final assignments](data/Plans.zip) · [Citation](citation.bib)

A county touching four districts counts as one divided county and three splits. We first minimize the number of divided counties, then minimize splits at that count. Both objectives are solved in all 140 instances on the reconstructed graphs. There are 111 common optima and 29 positive penalties. The total cost of the priority is 45 splits. Cases count chambers, including identical parameters for some pairs. None of these maps is an enactment recommendation.

[Compare both plans for all 140 cases](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/compare.html?plan=MD_CD) · [Download all county changes](atlas/comparison.csv)

## The opening maps

[Maryland on pages 1–2](main.pdf#page=1) shows why one more whole county can cost one extra split. Plan A uses the [minimum-split starting assignment](data/MD_CD-start.xz) from Shahmizad and Buchanan. The script checks its hash against the paired benchmark. Plan B is [the atlas plan](atlas/map.html?plan=MD_CD). To reproduce Figures 1 and 2, follow the [atlas instructions](atlas/README.md) for Maryland and run `python3 maryland.py` in the atlas directory with the compiled rings program and the original TIGER archive.

## Comparison with Shahmizad and Buchanan

Their [whole-county study](https://optimization-online.org/wp-content/uploads/2025/10/manuscript.pdf#page=27) settled 126 instances with default settings and 13 more with extra work. Florida Congress remained at 56–57. We reach 57 on the reconstructed graph. Identity with their original block files is unverified.

The [comparison table](main.pdf#page=19) covers all 14 exceptions. Under matched starts and 120-second limits, our development solver proved 140 optima and the authors’ code proved 98. The [42 timed differences](data/Matched-shortfalls.csv) include 29 default successes in their study, 12 settled with additional work and Florida Congress. The final column records the published outcome. The numeric columns come from [our paired runs](data/Frozen-140.csv).

## Independent audit and maps

The [audit](cert/) reproduces every whole-county optimum. The [case table](cert/status.csv) reports independent checks of all 140 split optima. All 140 have solver-free checks. The [30 new certificates](cert/portable.csv) replace 272 CP-SAT exclusions with 270 checked cut-and-branch proofs and two component enumerations. [Download the replay kit](cert/proofs.zip) or read the [proofs](main.pdf#page=38). The [earlier solver results](cert/five.csv) are retained for comparison. The audit verifies coverage of all 17 archived tree lists. The [paper](main.pdf) includes a linked map compendium. The [atlas](atlas/) adds road overlays, population and compactness scores. Regenerate the state sheets with `python3 compendium.py` before compiling main.tex twice.

## Read the results

- In Results.csv, whole and divided are complementary primary counts. Unrestricted is the minimum split count without the primary restriction. Start is the best split count among twelve primary optima. Arc and arc_lb give the separate secondary ARC search result and bound. Lower and upper incorporate the local support calculations and longer runs. Upper is always attained. Gap is upper minus lower. Saved is start minus upper. The SHA-256 covers the uncompressed final district labels.
- Plans.zip contains one xz file per case. Decompress it as little-endian unsigned 16-bit district labels starting at zero, one per block in ascending 15-digit GEOID order, including zero-population blocks. Starts.zip contains the twelve primary returns per case in the same format. Group g0 corresponds to A, through g3 for D. The primary solver retains the published starting map when it is already optimal. Credit for these starts belongs to Shahmizad and Buchanan.
- Frozen-140.csv and Frozen-summary.csv describe a paired comparison with an earlier tuned solver. Trials.csv, Cases.csv, Schedule.csv, Sweeps.csv and Summary.csv describe the later general portfolio. Do not interpret the difference between these experiments as an isolated effect of a restart. Lex.csv records the secondary ARC computation. The file support.jsonl records the subsequent support relaxations. Times for a secondary method do not include the earlier primary stage.

## Check without an optimizer

Use a little-endian system, Python 3.11 or newer with assertions enabled and a C++17 compiler for the block check.

    python3 check.py
    (cd lex && python3 cert.py)
    c++ -std=c++17 -shared -fPIC -O3 lex/replay.cpp -o verify_blocks.so
    python3 check_plans.py .

The first command checks reported counts and plan hashes. The second runs the integer enumeration for Arizona and Maryland. The last command needs the graph and population files below. It independently traverses every final district, checks the population interval, and counts both objectives. These checks do not independently prove the prior clustering optima, all whole-county bounds or the support solver bounds. To rebuild the PDF use pdfLaTeX twice on main.tex. Regenerate the timing profile with Python and Matplotlib via profile.py.

## Reconstruct the inputs

This analysis was conducted using data from the Redistricting Data Hub.
This data was generated using data from the Redistricting Data Hub.

Use the [Data Hub catalog](https://redistrictingdatahub.org/data/download-data/) and [terms](https://redistrictingdatahub.org/terms-and-conditions/) for noncommercial, nonpartisan research. The raw archives and access links are excluded. Download each benchmark state's 2020 Census adjacency archive into ~/Downloads using the name ss_census_2020_adjacencies.zip, with ss the lowercase state abbreviation. Compare hashes with data/RDH-graphs.csv. The seven states without a congressional case consist of six single-seat states and Hawaii. Hawaii is absent from the suite.

The pinned [experiment notebook](https://github.com/maralshahmizad/Political-Districting-to-Maximize-Whole-Counties/blob/54c37565b12617257231925a51175c071a72f061/src/max_whole_experiments.ipynb) specifies blocks. Save it as runs.ipynb and the [repository ZIP](https://codeload.github.com/maralshahmizad/Political-Districting-to-Maximize-Whole-Counties/zip/54c37565b12617257231925a51175c071a72f061) as paper.zip. Save Buchanan’s [block connector](https://github.com/AustinLBuchanan/data-downloader/blob/579c5b484644588fedf26635ffdb230e9f060d1a/lat_lon_connecter_2020_block_intracounty_then_intercounty.ipynb) as links.ipynb and the [tract connector](https://github.com/AustinLBuchanan/data-downloader/blob/579c5b484644588fedf26635ffdb230e9f060d1a/lat_lon_connecter_2020_tract_intracounty_then_intercounty.ipynb) as tract.ipynb. The three notebook Git blob IDs were checked against the repository trees. pack.py reads saved cell outputs without executing notebook code. Use the [Census PL files](https://www2.census.gov/programs-surveys/decennial/2020/data/01-Redistricting_File--PL_94-171/) from each state's directory, saved as lowercase postal codes with .zip appended.

Put those notebooks, the PL archives and paper.zip in this directory. Run the following from here.

    mkdir packed
    python3 pack.py
    python3 check_plans.py .

The county reference graph and clustering values in lex/reference.json and lex/ref.csv are drawn from the [Shahmizad–Buchanan minimum-splits benchmark](https://github.com/maralshahmizad/Political-Districting-to-Minimize-County-Splits). The projected county edges and populations must match to transfer the published bounds. The block adjacency is a reconstruction and may differ from the authors' private block files.

## Repeat the searches

Use Linux, Gurobi 12 with a suitable license, NetworkX 3.4.2 and Python 3.12. Launch scripts record the ARC environment, allocation and Slurm setup. Adapt them to an authorized account and local modules in a separate run directory. Source hashes apply before any edits. Timing, Gurobi tie-breaking and particular assignments can vary.

1. The paired directory contains the development solver and comparison harness. Put the pinned whole-counties repository's src Python files in paired/upstream and install its dependencies, including the projection utilities. Check pinned.sha256. The original method is invoked from the pinned code. The comparison is from ARC job 10002425.
2. The portfolio directory contains the general solver, including the previous construction as the second attempt. The original primary array was 10008559. Each task runs four trials in a rotated order. The portfolio uses a common 120-second clock.
3. For the secondary array use the archived primary outputs. Copy data/Starts.zip to portfolio-results.zip in this directory. From lex, compile merge.cpp as merge.so and link the parent directory's packed directory, two-letter PL ZIPs and portfolio-results.zip. Run python3 lex.py INDEX with a fresh results directory and a zero-based row index from instances.csv. The ARC array 10010173 covered all cases. For New York House, index 93, job 10010345 used the replacement bound.py and launch.sh from lex/retry in a separate folder. The original nonaccepted solver status was not logged numerically. The replacement used numeric focus 2, relaxed feasibility tolerances and a fallback to capacity if needed. Its restricted optimization reached the time limit. The 120 seconds here are a nominal budget and calls can overrun slightly.
4. In a fresh lex directory run python3 support.py Lex.csv to screen all unresolved cases and append solver bounds to support.jsonl. The actual screen used the first 139 records. New York House was absent. The support enumeration stops after 60,000 visits and omits truncated models. For targeted lifting, compile tree.cpp, anneal.cpp and reservoir.cpp from portfolio as shared objects in lex, link the inputs as above, create a lift folder and set PYTHONPATH=../portfolio. Use python3 lift.py MD_CD or other eligible cases, and python3 bridge.py for the additional Arizona construction. The recorded lifts tried AR_SH, AZ_SH, MA_SS, MD_CD, ME_SS, NJ_SH, SC_SS, UT_SH and WA_SH. Case-specific work is limited to the follow-up and the earlier tuned baseline comparison.
5. The archival scripts audit.py and final.py are for the original ARC logs, run identifiers, manifest hashes and compressed replay inputs. They are separate from the portable public checker. To replicate the score checks on the released assignments use check_plans.py.

The primary and secondary scripts include experiment settings for timing and provenance. The results depend on both the reconstruction and the population windows. An observed upper bound above the unrestricted score is insufficient evidence of an unavoidable trade-off.

## Longer secondary runs

The folder [deep](deep/) contains the prior 88-case result table and all 140 prior assignments. The follow-up targets the 52 rows with positive gap in that table, indexed from zero in file order. [Followup.csv](data/Followup.csv) compares the endpoints at that stage. [Followup.json](data/Followup.json) records candidate bounds and timings. Each support record gives a sorted list of zero-based county indices, the cutoff and the conditional bound. A cluster record gives the status and bound. A restricted construction never supplies a lower bound.

In a fresh copy of deep, link the same packed directory and state ZIPs used by lex. Run the following commands from that copy.

    mkdir results retry quick polish follow
    c++ -std=c++17 -shared -fPIC -O3 contact.cpp -o kernel.so
    c++ -std=c++17 -shared -fPIC -O3 region.cpp -o region.so
    python3 deep.py 0 360
    python3 guarded.py 49 255
    python3 regional0.py 19 215
    python3 regional.py 7 72
    python3 polish.py 27 32
    python3 finalbound.py 29,5,11,18
    python3 replay_bounds.py NJ_CD

Use separate output directories for independent searches on the same case. The last command reads the final data directory one level above deep and re-solves a bound at one below the reported lower endpoint. Omit the case name to attempt all strengthened bounds. It requires Gurobi and kernel.so but no block inputs. A time limit may leave a replay inconclusive. The block checker verifies feasibility independently of these computations.

## Tree experiments

The [tree analysis](tree/) starts with the 123-case release. [Tree.csv](data/Tree.csv) reports the 17 endpoint comparisons. [Tree.json](data/Tree.json) records the best lower bound by divided set, in the order given in tree/sets. The two historical follow-ups have separate snapshots. Run python3 integer.py in tree for the Illinois Congress proof or python3 replay.py IA_SH for a county-level solver replay.

## Four-case follow-up

The [neighborhood search and Florida tests](four/) start with the 136-case release. The historical endpoints in Tree.csv remain unchanged. The current Results.csv and Plans.zip supersede that snapshot. Run `python3 four/texas.py` for the Texas lower bound and use check_plans.py for the block assignments.

## Component enumeration

The [component tests](regions/) start from the 137-case snapshot and retain the earlier divided-set screens. They close California Congress with a new assignment, Florida Congress by separating the Panhandle, and Kansas House by exact cover. For the current plan labels and bounds use data/Plans.zip and data/Results.csv.
