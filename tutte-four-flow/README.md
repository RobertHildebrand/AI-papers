# Tutte’s four-flow conjecture at twenty odd vertices

Research question and direction by **Robert Hildebrand**. Drafts, proposed proofs and code by OpenAI Codex. Independent review pending.

**Tutte’s four-flow conjecture** says that every finite bridgeless graph with no Petersen minor admits a nowhere-zero four-flow. Can we orient the edges and assign each a value of 1, 2 or 3 so that every vertex receives as much as it sends?

[Read the paper](Descent/main.pdf) · [LaTeX](Descent/main.tex) · [Verification code](Descent/)

## Progress toward the conjecture

The proposed proof covers **at most 20 odd-degree vertices**, with no limit on the number of even-degree vertices. The earlier classification reaches 18. At exactly 20 the new argument would leave the flower snark as the only contraction-critical graph. It contains a Petersen minor. The unrestricted conjecture remains open in this work.

Two algorithms agreed on the flow status of all 532,762 candidate expansions that passed the graph tests, counting repeats. Both use the same generators. The key outstanding review question is whether the generators cover every possible critical expansion.

## Supporting drafts

- [Four-flows with at most eighteen odd vertices](Eighteen/main.pdf) gives the earlier classification.
- [Small cuts and odd vertices](ThreeOdd/main.pdf) bounds the regions that can contract to one vertex.
- [Petersen minors after two edge deletions](Rings/main.pdf) supplies the flower snark minor certificates.

## Reproduction

Run each set of commands in its own directory. Use Python 3.10 or later without optimization and GNU C++17.

## Descent

    bash run.sh

Compare with counts.txt, ignoring row order. Codes 0, 1 and 2 denote failure of simplicity or girth, existence of a flow and a flowless graph with a flowless proper contraction. Each candidate reaching a flow test is double-checked with the cycle-space algorithm. The expansion generators are shared.

## Eighteen

See README.md there. The main input is the classification checked with python3 verify18.py. The additional split bound uses the other checks.

## ThreeOdd

    python3 joins.py
    python3 regions.py
    g++ -O3 -std=c++17 boundary.cc -o boundary
    ./boundary < cases.txt

Only the local bound through cost ten is needed for Descent.

## Rings

    python3 check.py

Only the single-edge deletion witnesses for the 20-vertex flower are required here.
