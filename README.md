# <img src="mark.svg" width="34" alt=""> AI-generated papers

<p align="center"><a href="https://roberthildebrand.github.io/AI-papers/"><img src="solid.svg" width="420" alt="Projection of the convex hull of the 24 signed permutations of (2, 1, 1)"></a></p>

This repository collects AI-generated and AI-assisted papers that I create. It is a home for exploratory research, mathematical notes, revised arguments, and other paper-length projects developed with AI.

These papers are not necessarily intended for publication in a journal. Some are working drafts, personal investigations, or exercises in developing and documenting ideas. Their presence here does not imply that they have been peer reviewed or prepared for formal publication.

## Contributions

I welcome improvements to the work in this repository through pull requests, including corrections, clearer proofs, extensions, and formal verifications in Lean. Contributions that identify gaps or verify mathematical claims are especially welcome.

The [mathematical writing guide](skills/write-math-papers/SKILL.md) includes worked examples of comparing bounds, explaining proofs, and documenting what Lean checks. It can also be used as a standalone set of instructions for an AI writing assistant.

## Robotics

[Robotic truss assembly · 4 papers and 5 videos](https://roberthildebrand.github.io/AI-papers/truss-assembly/) · [Minimum crews (PDF)](truss-assembly/main.pdf) · [Code, data instructions and certificates](truss-assembly/) · [Compare four deck orders](https://roberthildebrand.github.io/AI-papers/truss-assembly/#comparison)

[Chained Stewart platforms · Papers, code and 16 videos](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/) · [Source archives](chained-stewart/gallery/code/) · [Interactive design comparison](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/papers/Assembler.html)

## Research catalogue

[Open Problems in Optimization, Discrete Geometry, and Combinatorics](open-problems/) · [PDF](open-problems/main.pdf) · [LaTeX](open-problems/main.tex)

The November 28, 2026 edition collects 174 questions with references, difficulty estimates, and indexes by topic and age. See the [status notes](open-problems/#status-notes) for developments since that edition.

## Papers

- [Keeping counties whole and minimizing the remaining splits](whole-counties/main.pdf) ([Interactive atlas](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/), [LaTeX](whole-counties/main.tex), [code and results](whole-counties/), [citation](whole-counties/citation.bib)). Robert Hildebrand · OpenAI Codex. **AI-generated working draft, pending independent review.** A comparison of two county objectives across 140 cases, with a [case-by-case audit](whole-counties/cert/status.csv) and a compendium of all maps. The cost of maximizing whole counties ranges from zero to four extra splits.

- [Critical regions on restricted parameter domains](restricted-domains/main.pdf) ([Video](https://roberthildebrand.github.io/AI-papers/restricted-domains/video.html), [LaTeX](restricted-domains/main.tex), [Lean and experiments](restricted-domains/), [BibTeX](restricted-domains/citation.bib)). Robert Hildebrand · OpenAI Codex. Ordering two parameters changes the growth rate of the maximum number of critical regions even when their individual ranges stay fixed. The draft gives matching bounds for fixed rational polyhedral domains, with partial Lean verification. AI-generated working draft, pending independent review.

- [CarryCount: Representation and exact integer point counting](carrycount/main.pdf) ([LaTeX](carrycount/main.tex), [code, data and Lean proofs](https://github.com/RobertHildebrand/CarryCount), [BibTeX](carrycount/citation.bib)). Robert Hildebrand · OpenAI Codex. A research monograph on the cost of representing a family of counts, evaluating a single instance and answering repeated questions about near-optimal solutions. AI-generated working draft, pending independent review.

- [Lot streaming in a 1+m hybrid flow shop: convexity, integer deadlines, and the complexity of multiple products](lot-streaming/main.pdf) ([LaTeX](lot-streaming/main.tex), [Lean](lot-streaming/lean/), [code and data](lot-streaming/), [BibTeX](lot-streaming/citation.bib)). Robert Hildebrand · OpenAI Codex. A backward capacity argument proves convexity and gives an exact integer deadline test. With several products the problem remains NP-hard even for real splits. AI-assisted preprint, pending independent review.

- [Random permutation coordinate descent with low-rank interactions](coordinate-descent/main.pdf) ([LaTeX](coordinate-descent/main.tex), [code and certificates](coordinate-descent/), [BibTeX](coordinate-descent/citation.bib)). Robert Hildebrand · OpenAI Codex. For a positive diagonal plus one outer product, a random permutation has a strictly smaller asymptotic second-moment factor than independent uniform draws in every dimension above one. A covariance argument extends the comparison to sufficiently large systems with well-spread factors and comparable diagonal entries. AI-generated working draft, pending independent review.

- [One price comparison improves stability in integer-splittable bin packing games](splittable-packing/main.pdf) ([LaTeX](splittable-packing/main.tex), [code and certificates](splittable-packing/computations.tar.xz), [BibTeX](splittable-packing/citation.bib)). Robert Hildebrand · OpenAI Codex. One price comparison improves the sharp order-only stability factor from 17/15 to 9/8 at minimum social cost. Two residual bins admit exact equilibria, and the sharp guarantee over capacities through 20 is 40/37. AI-generated working draft, pending independent review.

- [Universal Gomory mixed-integer cuts for arbitrary right-hand sides](universal-gmi/main.pdf) ([LaTeX](universal-gmi/main.tex), [BibTeX](universal-gmi/citation.bib)). A finite list of aggregation weights covers all real right-hand sides for a fixed rational matrix. The draft gives a determinant bound on split directions and a two-variable lower bound. AI-generated working draft, pending independent review.

- [Jointly optimal cutting planes for group problems](jointly-optimal-cuts/main.pdf) ([LaTeX](jointly-optimal-cuts/main.tex), [Lean](jointly-optimal-cuts/verification/lean/), [code and data](jointly-optimal-cuts/computations.zip)). Robert Hildebrand and Yuan Zhou study which cuts remove the most volume together in finite cyclic groups. AI-assisted working draft with partial Lean verification.

- [Polyhedral subdivisions closed under Minkowski addition](minkowski-subdivisions/main.pdf) ([illustrated edition](minkowski-subdivisions/illustrated.pdf), [LaTeX](minkowski-subdivisions/main.tex), [Lean](minkowski-subdivisions/lean/), [verification notes](minkowski-subdivisions/lean/Coverage.md), [results](https://roberthildebrand.github.io/AI-papers/#minkowski-subdivisions)). Robert Hildebrand’s AI-assisted working draft classifies subdivisions closed under cell sums. Partial Lean verification under explicit geometric hypotheses.

- [Counting and computing integer hulls](determinant-packing/main.pdf) ([source and checks](determinant-packing/PureHulls-Lean8.zip), [Lean coverage](determinant-packing/lean/COVERAGE.md), [results](https://roberthildebrand.github.io/AI-papers/#determinant-packing)). **AI-generated working draft, partially verified in Lean.** The vertex bound is linear in the largest absolute full minor, independently of the number of inequalities. The paper gives a dimension-26 separation, an exact exponential base of 3/2 for a weighted count, and deterministic enumeration. The sharper bit bound assumes single-exponential feasibility. Independent review pending.

- [Four-flows at twenty odd vertices](tutte-four-flow/Descent/main.pdf) ([supporting drafts and verification code](tutte-four-flow/)). Robert Hildebrand posed the research question and directed this investigation. OpenAI Codex drafted a proposed computer-assisted proof of Tutte’s four-flow conjecture for graphs with at most 20 odd-degree vertices, with no limit on even-degree vertices. Independent review is pending.

- [Capped tangents for maximum capture](maximum-capture/main.tex) ([PDF](maximum-capture/main.pdf), [code and logs](maximum-capture/replication.zip), [audit](maximum-capture/AUDIT.md)). **AI-generated draft pending independent review.** A two-item reduction for the sharp one-row logit bound, an adaptive search on 621 published cases and repeated tests through 5,000 sites.

- [A parameterized strengthening of the Pardalos–Vavasis hardness theorem](rank-one-iqp/main.pdf) ([LaTeX](rank-one-iqp/main.tex), [Python checks](rank-one-iqp/check_rank_one.py), [BibTeX](rank-one-iqp/citation.bib)). A proposed reduction from k-Clique uses 2k variables and one negative square, with a unit gap even over the reals. Research question and direction by Robert Hildebrand. Draft and proposed proofs by OpenAI Codex. Independent review pending.

- [Greedy depth-first search and graphic routing](dfs-leaves/main.pdf) ([LaTeX](dfs-leaves/main.tex), [checks](dfs-leaves/), [BibTeX](dfs-leaves/citation.bib)). A sharp 4-regular DFS leaf bound, a graphic path TSP guarantee and optimal parity repair for a fixed contracted tour. Research direction by Robert Hildebrand. Draft and proposed proofs by OpenAI Codex.
- [A three-point bound for graphic TSP](graphic-tsp/main.pdf) ([LaTeX](graphic-tsp/main.tex), [Lean proofs](graphic-tsp/lean/), [BibTeX](graphic-tsp/citation.bib)). The unrestricted bound improves the leading coefficient from 14524/10481 to 100643/72629. Lean verifies the general theorem and a refinement for optimal extreme points. Research question and direction by Robert Hildebrand. Draft and proposed proofs by OpenAI Codex.

- [Choosing a depth-first search for graphic TSP](scored-dfs/main.pdf) ([LaTeX](scored-dfs/main.tex), [Lean certificates](scored-dfs/ScoredDFS.lean), [BibTeX](scored-dfs/citation.bib)). For every fixed k ≥ 4, the proposed DFS rule gives a coefficient below 4/3 on k-vertex-connected simple graphs of maximum degree at most k+1. Lean checks nine finite certificates. The graph proof and general formula remain unformalized. Research question and direction by Robert Hildebrand. Draft and proposed proofs by OpenAI Codex.

- [Null contacts and maximal quadratic-free sets](quadratic-free/main.pdf) and [Prescribed facets of maximal quadratic-free cones](quadratic-free/facets.pdf) ([LaTeX](quadratic-free/main.tex), [Lean](quadratic-free/lean/), [verification scope](quadratic-free/), [integer checks](quadratic-free/check.py)). A short proof of the homogeneous characterization, a contact criterion for finite unions, and a classification of prescribed directions for negative index two. The follow-up gives a local coverage test, a sharp $2m$ facet bound and a diagonal stability criterion at equality when the positive dimension is free. AI-generated by Astra 6.3 at Robert Hildebrand’s request. Partial Lean verification, pending human review.

- [Sharp Graver bounds and arithmetic neighborhoods for integer programming](graver-circuit/main.pdf) ([LaTeX](graver-circuit/main.tex), [Lean](graver-circuit/lean/), [experiments](graver-circuit/experiments/), [SCIP plugin](graver-circuit/scip_run/)). Robert Hildebrand used Astra 6.3 to investigate the sharp one-row bound, develop the proofs and run the experiments. AI-generated draft pending human review.

- [Pose Optimization and Motion Planning for Chained Stewart Platforms](chained-stewart/main.tex) ([PDF](chained-stewart/main.pdf), [gait video](https://roberthildebrand.github.io/AI-papers/chained-stewart/), [code and data](chained-stewart/)). **AI-generated draft pending independent review.** Sharp force bounds, continuous optimal paths, interval verification and locomotion with changing supports.

- [A hierarchy of binary quotient group cuts](binary-quotient-cuts/main.tex) ([PDF](binary-quotient-cuts/main.pdf), [exact checks](binary-quotient-cuts/check_quotients.py)). The first three quotient dimensions give equal separation strength. An explicit family separates every later level, and the general approximation ratio remains open.
- [Slopes, additivity and binary complexity in the infinite group problem](infinite-group/main.tex) ([PDF](infinite-group/main.pdf), [exact checks](infinite-group/check.py)). **AI-generated by Astra 6.3. This draft has not been carefully checked.** Nine survey questions, including discontinuous facets with prescribed slope counts, a Lipschitz facet with infinitely many slopes, and a proposed polynomial-time extremality test for rational one-row input.

[Browse the paper catalog](https://roberthildebrand.github.io/AI-papers/)

- [Equivariant Perturbation in Gomory and Johnson’s Infinite Group Problem IV — The General Unimodular Two-Dimensional Case](equivariant-perturbation-iv/main.tex) ([PDF](equivariant-perturbation-iv/main.pdf), [Lean](equivariant-perturbation-iv/verification/lean), [Companion](equivariant-perturbation-iv/lean-verification-companion.pdf), [Slides](equivariant-perturbation-iv/finite-witness-proof-slides.pdf)). An AI-assisted alternative proof of the theorem of Hildebrand, Köppe, and Xu. A finite witness on the refined grid detects non-extremality for continuous piecewise linear minimal valid functions on the standard two-dimensional triangulation.

- [A sharp vertex bound for lattice 3-polytopes](lattice-flags/main.tex) ([PDF](lattice-flags/main.pdf), [Companion notes and checks](lattice-flags)). **AI-generated by Astra 6.3. This paper has not been carefully checked.** A polygon inequality gives a sharp vertex coefficient. Fifteen parameter triples remain open for the edge conjecture.

- [Midpoint triples and quantitative Helly numbers](quantitative-helly/main.tex) ([PDF](quantitative-helly/main.pdf), [Calculator and certificates](quantitative-helly)). **AI-generated working draft. Independent review pending.** The draft gives the exact value for 3 ≤ k ≤ n + 1, nine computer-checked witnesses, and a partial answer to the uniform bound question via intermediate-dimensional slicing.

- [Optimal values of cubic integer programs and compact certificates in dimension four](cubic-values/main.tex) ([PDF](cubic-values/main.pdf), [scope and citation](cubic-values/README.md)). **AI-generated draft, not independently checked.** Proposes a fixed-dimensional value bound, a reduction to ternary certificates in dimension four, an orthant approximation gap, a Square-Root-Sum reduction and short witnesses for algebraic quadratic feasibility.

- [A Short Proof of the Hildebrand–Köppe Bound for Quasiconvex Polynomial Integer Minimization](quasiconvex-ip/main.tex) ([PDF](quasiconvex-ip/main.pdf), [Lean estimates for Lemma 4](quasiconvex-ip/lean)). **AI generated by Astra 6.3. This paper has not been carefully checked.** A coordinate-line separation argument and a Euclidean grid simplify the rounding proof. A determinant identity controls the lattice bases along the recursion.

- [A short proof of the (k+1)-slope theorem](slope-theorem/main.tex) ([PDF](slope-theorem/main.pdf), [Lean proof and replay instructions](slope-theorem/lean)). **AI-generated by Astra 6.3. This paper has not been carefully checked.** A proof using the support function of the gradient polytope, with a facet criterion for Minkowski indecomposable polytopes.

- [Reconstructing the triangle closure from rays](triangle-closure/main.tex) ([PDF](triangle-closure/main.pdf)). **AI generated by Astra 6.3. This paper has not been carefully checked.** An alternative proof of the theorem of Basu, Hildebrand and Köppe.

- [An ETH Lower Bound for Reverse-Convex Integer Feasibility with a Boundary Hyperplane Cover](reverse-convex-eth/main.tex) ([PDF](reverse-convex-eth/main.pdf)). Research question and direction by Robert Hildebrand; AI-assisted mathematical draft. Gives a Clique reduction using axis-aligned boxes, establishing an ETH obstruction to dimension-sublinear exponents and W[1]-hardness in the dimension. Separates the variable-set-count result from the unresolved fixed-set-count case.

- [Extension Complexity Lower Bounds for Mixed-Integer Extended Formulations: A corrected argument using families of formulations](matching-milef-revision/main-online-revised.tex). An AI-assisted revision of an earlier paper by Robert Hildebrand, Robert Weismantel, and Rico Zenklusen. The draft gives a weaker lower bound using a family of formulations, explains the error in the original proof, and discusses the stronger results of Cevallos, Weltge, and Zenklusen. The LaTeX source is self-contained, including its bibliography.

- [Euclidean Steinitz Bounds for Graver Bases and Integer Programming](euclidean-steinitz-ip/main.tex) ([PDF](euclidean-steinitz-ip/main.pdf)). An AI-generated working draft deriving Graver, proximity, finite-state, and two-level block-matrix bounds from an explicit Euclidean Steinitz hypothesis. Includes literature comparisons and separates proved conditional consequences from the open four-block application.

## Versions and citations

To cite an individual preprint, use the BibTeX entry in its directory. Papers with citation metadata provide a copyable citation in its README and a downloadable `citation.bib` file:

- [Polyhedral subdivisions closed under Minkowski addition](minkowski-subdivisions/README.md#citation) ([BibTeX](minkowski-subdivisions/citation.bib)).

- [Counting and computing integer hulls](determinant-packing/README.md) ([BibTeX](determinant-packing/citation.bib)).
- [Open problems catalogue](open-problems/README.md#citation) ([BibTeX](open-problems/citation.bib)).
- [Chained Stewart platforms](chained-stewart/README.md#citation) ([BibTeX](chained-stewart/citation.bib)).
- [Binary quotient group cuts](binary-quotient-cuts/README.md#citation) ([BibTeX](binary-quotient-cuts/citation.bib)).
- [Slopes and additivity in the infinite group problem](infinite-group/README.md#citation) ([BibTeX](infinite-group/citation.bib)).
- [Equivariant Perturbation IV](equivariant-perturbation-iv/README.md#citation) ([BibTeX](equivariant-perturbation-iv/citation.bib)).
- [Cubic values and dimension-four certificates](cubic-values/README.md#citation) ([BibTeX](cubic-values/citation.bib)).

- [A sharp vertex bound for lattice 3-polytopes](lattice-flags/README.md#citation) ([BibTeX](lattice-flags/citation.bib)).
- [Midpoint triples and quantitative Helly numbers](quantitative-helly/README.md#citation) ([BibTeX](quantitative-helly/citation.bib)).
- [Quasiconvex integer minimization](quasiconvex-ip/README.md#citation) ([BibTeX](quasiconvex-ip/citation.bib)).

- [Short proof of the slope theorem](slope-theorem/README.md#citation) ([BibTeX](slope-theorem/citation.bib)).
- [Reverse-convex feasibility ETH lower bound](reverse-convex-eth/README.md#citation) ([BibTeX](reverse-convex-eth/citation.bib)).
- [Euclidean Steinitz bounds](euclidean-steinitz-ip/README.md#citation) ([BibTeX](euclidean-steinitz-ip/citation.bib)).
- [Corrected matching MILEF argument](matching-milef-revision/README.md#citation) ([BibTeX](matching-milef-revision/citation.bib)).

These entries identify the dated working drafts. When citing a particular argument or theorem, also identify the exact revision: replace `main` in the citation URL with the full Git commit identifier of the version you read, and record that identifier in the `note` field. A commit permalink fixes the version; a `main` link follows later edits. Only use a commit that contains the cited manuscript.

Preserve released revisions in Git history and record substantive corrections as new commits. The draft date is not a DOI, release tag, or claim of peer review.

The suggested entries are title-led. Repository ownership, curation, and use of an AI tool do not by themselves establish manuscript authorship. If a confirmed author list is adopted for a revision, update its citation accordingly. For AI-assisted revisions of earlier work, cite the original work separately when discussing its results and identify this repository version when discussing its changes; retaining original names in a source file does not establish approval of the AI-assisted revision.
