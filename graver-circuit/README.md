# Sharp Graver bounds and arithmetic neighborhoods for integer programming

Robert Hildebrand used Astra 6.3 to develop the research, generate the manuscript and Lean proofs, implement the algorithms, and run the experiments. This paper has not been carefully checked by a human.

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Formal proofs](lean/)

For a row with $s\ge 3$ distinct positive entries, the supremum of the largest Graver length divided by the largest circuit length is $s-2$. Every three-entry row attains equality. At four or more entries the inequality is strict on every individual row.

## Computational materials

- [Standalone optimization and warm starts](experiments/README.md)
- [SCIP plugin, public benchmark and controlled tests](scip_run/README.md)

Install the pinned Python dependencies in either directory. Run `python summary.py` in experiments and `python audit.py` in scip_run to check the archived tables. Run `python check.py` in experiments for the independent small-instance tests. The directories document how to regenerate the runs in fresh copies. The paper compiles with two passes of pdflatex on main.tex. The numerical experiments and the consequences beyond the one-row theorem are outside the formal verification.

## Reproduce the proofs

With elan installed, from this directory run

```sh
cd lean
lake exe cache get
lake build
```

The project pins Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The final declarations print their axiom dependencies. The check used only `propext`, `Classical.choice`, and `Quot.sound`.

| File | Declaration | Statement |
| --- | --- | --- |
| [Height.lean](lean/Height.lean) | `SharpRow.Height.three_upper`, `strict_upper` | The length bound for every primitive vector in each signed orthant. The proof constructs a sparse pair decomposition and proves the height estimate. |
| [SharpRow.lean](lean/SharpRow.lean) | `SharpRow.sharp_witness` | For every number of primes and precision denominator, the constructed row has the required cardinality, its displayed partition identity is primitive, and all pairs satisfy the circuit estimate. |
| [Proofs.lean](lean/Proofs.lean) | `SharpRow.sharp_ratio` | For every $k\ge2$ and $n\ge1$ there is a row of $k+2$ magnitudes and a primitive identity of length $L$ with $nkC\le nL+C$, using the actual maximum circuit length $C$. |
| [Proofs.lean](lean/Proofs.lean) | `SharpRow.pair_primitive`, `three_example` | The gcd-reduced two-entry relation has only trivial subidentities. The row $(1,2,3)$ also gives a checked equality example. |

The upper theorems encode a signed kernel vector by its absolute coordinate counts in a fixed orthant. The lower theorem uses the equivalent partition-identity definition. The real supremum in the paper is expressed in Lean by the universal upper inequalities and arbitrarily close rational witnesses. Literature priority and algorithmic running times are outside the formal statements.
