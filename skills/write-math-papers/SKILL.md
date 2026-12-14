---
name: write-math-papers
description: Draft, revise, or audit mathematical research papers in LaTeX or prose. Use for theorem statements, proof exposition, abstracts, introductions, comparisons with prior work, examples, figures, algorithms, computational evidence, and descriptions of Lean verification. Especially useful for discrete mathematics and optimization.
---

# Write a mathematical research paper

Write for a mathematician who knows the field but has never seen this argument. By the end of the introduction the reader should be able to state the question, the answer, the improvement or limitation, and the main idea. By the end of the proof the reader should be able to check every implication.

## Choose the task

- **New paper.** Start with the strongest defensible statement. Work backward through the proof before writing the abstract. Deliver a readable manuscript with references and source files in the requested format.
- **Revision.** Identify the current main file, included files, bibliography, supplement, and target venue. Read the existing proof before changing the claims it supports. Preserve notation, labels, author choices, and unrelated edits unless a change solves a specific problem. Propagate mathematical changes to every summary and dependent statement.
- **Shorter proof.** List the steps and external theorems used by each proof. Say exactly which case split, construction, assumption, or dependency disappears and what replaces it. Count work moved into a new lemma or a stronger black box.
- **Audit.** If asked only for a review, leave the sources untouched. Lead with the most consequential issue, give a pinpoint reference, show the failed inference or counterexample, and state what survives. Distinguish an omitted justification from a false claim.
- **Narrow request.** Apply only the relevant steps. For an abstract edit, return a usable abstract. For an incomplete argument, give the strongest proved version and isolate the missing implication.

## Establish the claims before polishing

For each headline result, record the following privately while working. Use a comparison table in the paper only if readers need to compare several cases.

| Question | What to record |
| --- | --- |
| What is quantified? | Objects, domain, parameter ranges, dependencies, exceptions, and order of choices |
| What is guaranteed? | Exact conclusion, strictness, additive terms, probability, and running time if proved |
| What was known? | Closest comparable theorem, its hypotheses, source version and precise location |
| What changes? | Numerical gain, broader domain, new method, simpler proof, or a boundary example |
| What supports it? | Proof dependencies, external inputs, computation, formal declaration, and any open step |

Read the relevant primary statements and check for newer versions or corrections when making a literature claim. Verify author names, titles, dates, theorem numbers, and identifiers. Cite the version whose numbering you use. Explain transformations needed to compare two formulations. If the search was limited, identify the specific result improved and leave priority open. Never invent a citation, a verification run, or a theorem to fill a gap.

Label conditional results where they first appear. If a step fails, trace its consequences through the dependency chain. Save independent lemmas, prove a restricted conclusion when possible, and remove unsupported claims from the title, abstract, figures, and conclusion.

## Build the first two pages

1. **Title.** Name the object and the distinguishing result or method. Use a precise parameter or class when it changes the meaning. Drop phrases such as “some new results on.”
2. **Abstract.** Give the problem and scale, the exact result with scope, the closest comparison, and the mechanism that makes it work. Include a consequence when it matters. Prefer a few sentences intelligible without the bibliography. Follow the venue’s length and notation rules.
3. **Opening.** Start with a mathematical question or a small obstruction. Define the objects needed to read the main theorem. Defer machinery used only in the proof.
4. **Contribution.** Put the main theorem early. Follow it with an interpretation, a concrete instance, and the comparison on the same class. Give an important parameter-dependent gain its own labeled statement. State where a competing bound still wins.
5. **Proof idea.** Identify what the obvious approach loses, what the new construction preserves, and how that changes the final estimate. End with the reason the technical sections are needed. Omit a section-by-section itinerary if the dependency is already clear.

**Example opening.** A tour in an unweighted graph is a closed walk that visits every vertex. How much longer can a shortest tour be than the lower bound obtained by requiring two units of capacity across every cut? The answer depends in part on how far the relaxation’s optimum lies above the number of vertices.

This opening motivates two quantities. Define both precisely before using their symbols. Give the answer immediately afterward.

## Make improvements measurable

- Put old and new guarantees in the same units. Match hypotheses, benchmark, objective direction, computational model, and parameter regime. Keep worst-case, expected, asymptotic, and instance-specific statements separate.
- For decreasing positive bounds from $a$ to $b$, compute the absolute drop $a-b$ and the relative reduction $(a-b)/a$. Multiply the latter by 100 for a percentage. Retain exact fractions until the end. Round upper bounds upward and lower bounds downward when the rounded value must remain valid.
- If the old result is the best of several upper bounds, compare with their minimum at the **same** parameter. Prove dominance or give the crossover ranges. Retain finite-size corrections when comparing finite instances. Separate an improved leading coefficient from pointwise dominance.
- Distinguish a bound on an optimum from an algorithm that attains a guarantee. An integrality-gap upper bound alone supplies neither a rounding procedure nor its running time.

**Worked comparison.** Replace “The algorithm significantly improves the approximation factor” with the following when the proof and cited benchmark support it.

> On simple 4-vertex-connected graphs of maximum degree at most five, the ratio is at most $69/52$. This lowers the $4/3$ benchmark by $1/156$, or $1/208$ of the benchmark (about 0.481%). The earlier $9/7$ guarantee is stronger on the 4-regular subclass.

Check the arithmetic by putting both fractions over 156. In a manuscript, cite each benchmark beside the comparison. See the [scored DFS draft](https://github.com/RobertHildebrand/AI-papers/blob/1a4408261143c809eb1115caef1a6522d576a206/scored-dfs/main.tex) for the class distinction.

**Worked parameter step.** Suppose $n>0$, $L$ is a minimization LP optimum, and the proof gives $\ell/L\le a-b(L-n)/L$ for $b\ge0$. If $L\ge(1+\varepsilon)n$ with $\varepsilon\ge0$, then

$$
\frac{L-n}{L}=1-\frac nL\ge\frac{\varepsilon}{1+\varepsilon},
\qquad
\frac{\ell}{L}\le a-b\frac{\varepsilon}{1+\varepsilon}.
$$

At $\varepsilon=0.1$ the saving is $b/11$. A feasible primal solution of cost $1.1n$ supplies an upper bound on $L$. To invoke this refinement, establish a lower bound, for example by a dual certificate. Check equality at the threshold and justify any strict inequality separately. See [Theorem 1A and the comparison at equal excess](https://github.com/RobertHildebrand/AI-papers/blob/1a4408261143c809eb1115caef1a6522d576a206/graphic-tsp/main.tex).

## Write statements readers can reuse

- Use one symbol per role. Keep a private notation list with object, type, first use, and scope. Introduce a symbol in the sentence explaining why it is needed. Repeat a crucial definition after a long interruption.
- Give each theorem the inputs, assumptions, output, and strength of guarantee. Make clear which constants are universal, which depend on fixed parameters, and which objects are chosen after seeing the instance.
- Name the mathematical property in a lemma heading. State the reusable implication without surrounding construction details when possible. Identify the first place each unusual hypothesis enters.
- For equivalences, write both directions. For equality of sets, track both inclusions in the correct ambient space. For an extremal claim, exhibit attainment or explain a limiting family. For a counterexample, verify every hypothesis before showing the failed conclusion.

## Make the proof checkable

Start a long proof with its strategy. Before a technical lemma, state what it will buy. Afterward, explain how to use it. Within the proof, introduce the witness, verify its properties, and return to the exact target. Spend detail on the point where a plausible alternative would fail.

**Example of a hidden choice.** Suppose $T\le A+2h(M)$ and $T\le B-3h(M)$ hold for a common matching $M$. Three copies of the first inequality and two of the second give $5T\le3A+2B$. If each estimate permits its own matching, the sum retains $6(h(M_1)-h(M_2))$. Prove the existence of a common witness, or establish the order needed to discard the remainder. A separate existence assertion for each estimate does not suffice.

**Example of a missing converse.** Let $P=\{(x,0):0\le x\le1\}$ and $Q=\{(x,1):0\le x\le1\}$. Their projections onto the first coordinate are both $[0,1]$, yet $P\cap Q$ is empty. To prove $\pi(P)\cap\pi(Q)\subseteq\pi(P\cap Q)$ in a particular application, construct a single lift satisfying both systems. This example belongs just before the lemma that constructs such a lift.

Run a second pass against the proof.

- Test the smallest allowed dimension, empty sets, zero denominators, ties, equality cases, disconnected objects, and degenerate faces as applicable. Explain base cases excluded by a reduction.
- For each exchange, verify feasibility and the direction of the objective change. For induction, specify the decreasing quantity and preservation of the hypotheses. For limits, justify attainment, compactness, or passage through an operation.
- Identify the multiplier and its sign when combining inequalities. Check the direction after division. Recompute constants with exact arithmetic. Explain the nontrivial line of a display in words.
- Expand “clearly,” “similarly,” or “without loss of generality” when it hides a choice, symmetry, or construction. For a cited theorem, map its hypotheses to the present objects.
- End with the claimed quantifiers. A proof for each fixed parameter may allow a different algorithm for each value. State uniformity only if the proof provides it.

## Explain algorithms, experiments, and formal proofs

**Algorithms.** Give input, output, initialization, choices, updates, and stopping rule. Prove feasibility, progress, termination, quality, and complexity separately. Identify encoding lengths, oracle costs, precision, and parameter dependence. For randomized procedures specify the source of randomness, success probability, and whether the cost guarantee is expected or holds with high probability.

**Computations.** Distinguish discovery, numerical evidence, exhaustive enumeration, and independently checked certificates. Explain why the search space is complete, how symmetries are handled, and how the checker connects to the theorem. Give reproducible commands, data provenance, versions, tolerances, hardware, time limits, and treatment of failures where relevant. A timeout is an unresolved run.

**Formal proofs.** Map each paper statement to a stable link, file, and declaration. Compare definitions and quantifiers, including imported hypotheses. Check the toolchain, build target, placeholders, axiom dependencies, and the exact revision tested. Separate a successful build from a check that the formal statement matches the prose. If relying on someone else’s run, attribute it. Avoid blanket labels for a paper with partial coverage.

> Lean checks the nine numerical certificates. The argument that these inequalities imply a tour bound for every graph in the class is given in the manuscript and remains outside that formalization.

Use this wording only for the [corresponding certificate check](https://github.com/RobertHildebrand/AI-papers/blob/1a4408261143c809eb1115caef1a6522d576a206/scored-dfs/ScoredDFS.lean). Substitute the actual boundary for other projects. Preserve agreed human contributions and disclose AI assistance accurately under the applicable venue policy. Never infer authorship, approval, or peer review from a repository owner or a successful build.

## Edit the page as well as the prose

- Give each paragraph one mathematical job. Prefer concrete verbs such as “contract,” “lift,” or “sum.” Make every pronoun’s referent unambiguous. Read sentences containing displays aloud and punctuate them as sentences.
- Use semantic LaTeX commands and stable labels. Refer to statements by role as well as number. Align derivations at the relation that changes. Break long displays at logical boundaries. Number equations readers will revisit.
- Draw a figure when it resolves a choice, a decomposition, or a geometric obstruction. In TikZ, label the same vertices and sets as the proof. Distinguish edge types by line pattern and label as well as color. State which features are forced and which are illustrative. Explain the inference in the caption and refer to the figure at that step.
- For example, draw the search path from $x$ through $v$ to $y$ with solid edges and the back edge $xy$ dashed. A useful caption explains that $y$ was still available when $x$ chose $v$, which permits a comparison of their scores. Show that timing in the proof.
- Put the main logical steps in the body. Move repetitive tables, implementation details, or lengthy subsidiary calculations to an explicitly referenced appendix. Preserve enough information to check the argument.

## Finish with three readings

1. **Reader.** Read only the title, abstract, introduction, main statements, and captions. Can a colleague explain the new result, its scale, and its limits? Remove promises the paper never fulfills.
2. **Referee.** Trace each headline claim backward to its dependencies. Try to falsify the most fragile inference. Check references, constants, special cases, and the boundary between proved and conjectural claims.
3. **Production.** Use the project’s build instructions. Resolve missing citations, references, glyphs, and material overflow. Inspect the rendered PDF for clipped equations, illegible figures, stranded headings, and broken links. Check the page limit, anonymization, and supplemental files. Report what was built and checked, what remains open, and any material assumptions introduced during editing.

## Models to study

Use these as examples of specific decisions. Adapt the techniques to the reader and venue. Write original prose.

| Resource | Exercise |
| --- | --- |
| [Paul Halmos, How to Write Mathematics](https://sites.math.washington.edu/~lind/Resources/Halmos.pdf) | Specify the reader’s background, then remove preliminaries that reader already knows. |
| [John N. Tsitsiklis, A Few Tips on Writing Papers with Mathematical Content](https://web.mit.edu/jnt/www/Papers/R-20-write-v5.pdf) | Make a notation list and an outline before line editing. |
| [Terence Tao, Give appropriate amounts of detail](https://terrytao.wordpress.com/advice-on-writing-papers/give-appropriate-amounts-of-detail/) | Identify the step a specialist might doubt and expand it before adding routine algebra. |
| [Francis Su, Writing Math Well](https://math.hmc.edu/su/writing-math-well/) and [Knuth, Larrabee and Roberts, Mathematical Writing](https://www-cs-faculty.stanford.edu/~knuth/klr.html) | Read a paragraph containing formulas as continuous English. Repair fragments and ambiguous references. |
| [Hao Huang, Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture](https://arxiv.org/pdf/1907.00847) | Read Theorem 1.1 and its immediate context. Separate the sharp graph statement from its application to Boolean functions. |
| [Thomas Rothvoß, The matching polytope has exponential extension complexity](https://arxiv.org/pdf/1311.2369) | Study how the abstract introduces the measure, answers the question, and transfers the result to TSP. |
| [András Sebő and Jens Vygen, Shorter tours by nicer ears](https://arxiv.org/pdf/1201.1870) | Pair each guarantee with its problem variant. Identify the common proof idea before describing the variants. |
| [Diomidis Spinellis, LaTeX advice](https://github.com/dspinellis/latex-advice) | Inspect a typesetting example while revising an equation, table, or figure. Check the result in the rendered paper. |
