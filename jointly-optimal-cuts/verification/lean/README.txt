Lean verification companion
===========================

Build: cd verification/lean && lake build
Pinned Lean: leanprover/lean4:v4.34.0-rc2
Pinned Mathlib: v4.34.0-rc2; lake-manifest.json pins dependency commits.
First-time setup: lake update (requires network access for libraries/cache).
Build outputs under .lake are ignored; no default toolchain is changed.

Checked statements and manuscript scope
--------------------------------------
Fourth.lean:
  fourth_lower_half proves the scaled lower bound of 3 for regular indices
  4 <= j <= T/2 directly from subadditivity, the endpoint and step bound.
  fourth_upper_half uses symmetry, the step envelope and an explicit
  doubling inequality in the tail. The tight-row classification, short steps
  2 and 3, product comparison for these blocks, four-cut search and final
  optimality and large-budget counterexample are not formalized end to end.

MiddlePrefix.lean:
  full_middle_prefix proves the complete middle-prefix inequality for even
  d and 2 <= L <= d-2 by reflection and strong induction. Subadditivity is
  stated on natural indices up to d, with index zero allowed (set p 0 = 0).
  No sorting, symmetry, primality or external certificate is assumed.
  The sharp coefficient-floor theorem and its attainment are not formalized
  end to end. Earlier packing and nine-prefix proofs below are retained.

JointCuts.lean / Certificates.lean:
  Nonnegative rational linear-certificate implications; all 18 base packing
  certificates (capacities 12,14; item sizes 2..L, 2<=L<=10); decomposition
  of even d>=60 as 12a+14b; three q17 rational prefix inequalities.
  Certificates are universally quantified implications, not sampled tests.

Prefix.lean / RealCore.lean:
  Full nine-prefix lemma, including its fractional form for every even d>=60,
  first over an abstract ordered field and then over Mathlib Real.
  nine_prefix_real is the earlier restricted real-valued statement.
  uniform_positivity_minimal_conditions proves Lemma 2.1 over ZMod q for prime q,
  from nonnegativity, zero normalization, subadditivity, and symmetry.
  prime_reach proves the bounded multiplier needed in that proof. The standard
  equivalence between these function conditions and minimal validity remains
  a literature input; it is not re-proved in Lean.

Positivity.lean:
  General repeated-subadditivity lemma and the conditional positivity theorem
  used by RealCore.lean. Its reachability hypothesis is discharged there.

Products.lean:
  ramp_product_formula: product of 1/D,...,n/D is n!/D^n.
  two_ramp_product_formula: exact product of the two coefficient ramps.
  multiplicative_product_ratio: factorial expression in Proposition 5.1 with
    n=q-k and r=k-1, for the explicitly defined ramp products.
  second_cut_product_ratio: the k=2 specialization 2*(n/(n+1))^n, n=q-2.
  These are coefficient-product identities. StandardInputs.lean proves the
  Lebesgue-volume formula and the resulting ratio given the ramp identifications.
  Multipliers.lean proves the identification in least-residue coordinates.

FixedLimit.lean:
  ratio_factorization: factorial ratio into finite normalized product and power.
  fixed_product_ratio_limit: its limit for fixed r, namely
    (r+1)^r/r! * exp(-r).
  No analytic limit assumption is supplied; Mathlib limit theorems prove it.
  Multipliers.lean transfers this limit to the actual volume ratio.

Overlap.lean:
  cutRegion is the actual finite-dimensional closed cutoff in the orthant.
  intersection_subset_average proves containment in the averaged cut.
  intersection_measure_le_average proves the corresponding measure inequality
    for any measure, including Lebesgue measure; no volume formula is assumed.
  overlap_factor_le_one proves the square-root AM-GM factor bound.
  overlap_ratio_sq_antitone and overlap_ratio_antitone prove monotonicity.
  eta_lt_one proves strict separation of the constant for 0<j<k.
  product_overlap_bound proves amplification by a selected subset of factors.
  These are ingredients of Theorem 4.2 and Lemma 5.2. Their particular first-
  segment estimates remain open. GeometricOverlap.lean proves the general bound.

Limits.lean:
  shifted_power_limit: (n/(n+r))^n -> exp(-r).
  second_cut_formula_limit: the k=2 scalar expression tends to 2/exp(1).
  union_limit_of_overlap_bound: conditional transfer from a convergent individual
    ratio and a geometric overlap bound to the union limit.
  overlap_rate_positive: positivity of log(3)/2-2*log(2)/3.
  FixedOverlap.lean proves the explicit geometric bound. The first Taylor
  correction and the full asymptotic corollary remain unformalized.

Trust and remaining work
------------------------
No sorry/admit placeholders, custom axioms, native_decide, or external solver
conclusions are used. Audit.lean prints axiom dependencies for every declared
project theorem; only propext, Classical.choice, and Quot.sound are expected.
Lean checks the proofs generated from certificate data; Python is not trusted.

This is NOT an end-to-end verification of the paper. In addition to the gaps
above, the angular integral in Theorem 3.1, vertex enumeration
from order 13 onwards and the general optimality theorems are not yet formalized.
The manuscript scope table distinguishes checked ingredients from full proofs. No theorem is upgraded by assuming its own conclusion.

Regeneration
------------
From repository root: python3 verification/lean/generate.py
This regenerates Certificates.lean only. Other modules are maintained directly.
Run lake build after regeneration. Audit.lean must include any new theorems.

Structural and selection additions (October 3, 2026)
--------------------------------------------------
Obstruction.lean: finite_slack_scale and tight_inequality_obstruction prove
  the extrapolation proof for arbitrary real vector spaces and finitely many
  affine inequalities. Extreme points use Mathlib's actual definition. No
  boundedness or extra separation assumption is supplied. The manuscript's
  affine-space formulation uses a choice of origin to give these coordinates.
Structural.lean: fractional-tournament internal-sum identity, row bound, and
  cyclic defect-row identity; complete subset, enumerated-prefix, and total
  inequalities for arbitrary finite abelian groups. No primality is needed.
  The prefix theorem requires only an injective list of nonzero group elements;
  it holds for every choice, so also a sorted prefix. Application to P_{m,t}
  via the paper's separate tail-polytope lemmas is not formalized.
Selection.lean: actual finite unions of measurable sets; diminishing marginal
  measures; submodularity in ENNReal; union/marginal and uniform marginal bounds.
  The pair certificate is proved for an abstract score satisfying symmetry,
  diagonal normalization, and the individual-score upper bound. The triple
  certificate covers strictly ranked three-member competitors and its two
  comparison cases. Finite-set ranking, smaller subsets, uniqueness and the
  vertex-to-polytope extension are outside this module. See Classification.lean. The original real greedy recurrence is extended in Greedy.lean below to
  the full finite-family coverage guarantee, including the marginal step and
  1-1/e bound.
  The posterior ratio algebra is checked; existence/suprema/extreme attainment
  and transfer of ENNReal measure bounds to the manuscript's finite real
  volumes remain to be connected.
Ordering.lean: the log derivative, its positivity, strict growth of b(n),
  factorial-power recurrence, and strict adjacent-product comparison. Opposite
  multiplier identity remains open. See Multipliers.lean for actual volumes.
Majorization.lean: product increase under an equalizing two-coordinate transfer,
  strict equality condition, and full two-coordinate prefix-product implication.
  StandardInputs.lean now proves the arbitrary-dimensional version with equality.

These modules are included in the default build and Audit.lean. No placeholder
proofs or custom axioms have been introduced to represent remaining work.

Coverage and geometry additions (October 3, 2026)
------------------------------------------------
Greedy.lean supersedes the earlier conditional greedy scope. It checks the
  union-gain bound from diminishing returns, the marginal-gap step, finite-k
  approximation factor and 1-1/e comparison. It instantiates these with actual
  real-valued measures of finite unions, proving finiteness and the marginal
  identity. Theorems take an exact greedy trace (next set and maximizing choice)
  as input, allow repeated choices after exhaustion, and check admissibility
  and cardinality. They compare against every candidate subset of size <=k.
  An executable maximization algorithm is not supplied; exact choices remain
  the mathematical hypothesis, as in the paper. UnionOpt.lean now proves the
  extreme-optimum reduction for compact positive families.
FiniteGeometry.lean checks:
  * Exact three-set union identity with triple-intersection remainder and
    its lower bound for measurable sets of finite measure.
  * Unit-simplex inclusion; exact diagonal cutoff/common-core and satisfying-
    all-cuts thresholds from a fixed coefficient sum.
  * Coefficient sum from minimal-function symmetry over any finite group.
  * Two-way multiplicative coefficient comparison from absolute error.
  * Dilated-cut containment, actual Lebesgue-volume distortion for finite
    unions, and uniform extended-real supremum comparison.
  * Measurability of cutoffs and finiteness from a positive coefficient bound.
SymmetryProduct.lean checks the actual pairing identity for arbitrary
  symmetric vectors of length 2n+1, derives the midpoint 1/2, and allows
  appending the endpoint coefficient one. This proves the polynomial product
  identity. StandardInputs.lean proves the separate simplex-volume formula.
CutApplications.lean specializes the triple lower bound and greedy coverage
  guarantee to cutoff volumes, and proves real-valued coefficient-error volume
  inequalities. The real supremum comparison explicitly assumes boundedness
  and nonempty paired families. Matching these families to all the manuscript's
  OPT definitions and proving its final stability gap/ratio consequences remain
  separate work. Common-core volume asymptotics also remain unformalized.

Section calculations (October 3, 2026)
------------------------------------
SectionCalculations.lean checks eight additional scalar statements:
* All three distance lower bounds for real q >= 61, given the displayed
  rational distance formulas (not their coefficient-sum derivation).
* Integer exponent comparison d^2 >= 1+3(d-1).
* Uniform relative-error conversion from explicit individual and deficit bounds.
* Fourier separation threshold q >= 384 K implies mean lower bound 1/24.
* Modified 3-cut exceptional-constraint interval equivalence.
* Both endpoint coefficient-product ratios.
* Strict limiting-score comparison given e > 8/3, and its specialization
  to Real.exp 1 using Mathlib's proved exponential bound.
No literature axioms were added. Geometry, the full Fourier calculation,
minimality and extremality of the modified cut, and the required identifications
remain separate proof obligations. See the verification table in the manuscript.

Explicit literature interface (October 3, 2026)
---------------------------------------------
LiteratureReduction.lean defines FiniteMinimalProfile using nonnegativity,
zero normalization, modular subadditivity and symmetry. Their equivalence to
minimal validity is not proved here. BCDSZRearrangement is a proposition
representing Theorem 3.1 of Basu--Conforti--Di Summa--Zambelli (2019),
Optimal cutting planes from the group relaxations, DOI 10.1287/moor.2018.0964.
Accepted manuscript: https://eprints.lse.ac.uk/90017/1/Zambelli_Optimal-cutting-planes_Accepted.pdf
Its formal formulation uses a permutation of Fin(q-1) to express preservation
of the nonzero coefficient multiset, sortedness, and minimal conditions at
right-hand side q-1. The paper theorem applies because b is nonzero and
symmetry excludes the identically zero function. Finite permutation existence
from multiset equality is included in this literature interface, not derived.

The endpoint, nonwrapping subadditivity, nine-prefix application, product
preservation under a supplied permutation, and prefixTotal finite-sum identity
are proved without this literature hypothesis. sorted_nine_prefix_reduction
takes it explicitly and constructs a sorted profile with preserved product,
transferred coefficient lower bound, and improved prefixes for all prime q>=61.
No global axiom is declared. An audit listing only standard logical axioms
does NOT mean this conditional theorem has no mathematical hypotheses.
The final global optimality assembly remains unformalized.

Standard literature inputs and deductions (October 9, 2026)
---------------------------------------------------------
StandardInputs.lean defines six named propositions, bundled optionally as
StandardInputs. None is a declared axiom, and each downstream theorem takes
only the inputs it actually uses:
* SimplexVolumeInput: volume.real of the positive axis-intercept simplex is
  1/(d! times the coefficient product). Standard determinant/simplex formula.
* StrictLogMajorizationInput: Karamata for log in increasing-coordinate order,
  including strict equality characterization for sorted positive vectors.
  Reference: Marshall, Olkin, Arnold (2011), Inequalities: Theory of Majorization
  and Its Applications, DOI 10.1007/978-0-387-68276-1. This is deliberately the
  log specialization, rather than a formalization of general Karamata.
* BauerMaximumInput: continuous convex objectives on nonempty compact convex
  subsets of finite-dimensional real space attain a maximum at an extreme point.
* MinimalityInput: the finite-prime Gomory--Johnson characterization connects
  actual integer group validity and pointwise minimality among nonnegative valid
  functions to FiniteMinimalProfile. Validity is defined using all nonnegative
  integer residue vectors with group sum b. Coordinates outside 0,...,q-1 are
  ignored. It does not claim the characterization for signed functions.
* BCDSZRearrangement: the previously documented finite-prime sorting theorem.
* BVQuadratureInput: left uniform-grid integration error at most V/q, with
  q>0, integrability on [0,1], and extended total variation <= ofReal V explicit.

Existing Mathlib proofs supply (not assume) change of variables, Tonelli,
Hilbert-basis Parseval, and Stirling asymptotics. Exact library entry points:
  MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
  MeasureTheory.lintegral_prod
  HilbertBasis.tsum_inner_mul_inner
  Stirling.factorial_isEquivalent_stirling
Availability is compiler-checked; standard_parseval instantiates the Hilbert
basis theorem over the reals. This does not compute sawtooth Fourier coefficients,
verify our radial Jacobian, or apply Stirling to the manuscript's tree sequence.

Current scope (December 2026)
-----------------------------
prefix_weighted_nonneg proves summation by parts for decreasing nonnegative
weights. strict_log_majorization discharges StrictLogMajorizationInput by
applying the strict tangent inequality to b_i/a_i. The named proposition is
retained for reference. Neither prefix_product_from_karamata nor
cut_volume_from_prefix needs a majorization hypothesis anymore.

JointCuts.triple_from_optimal_pair in FiniteGeometry.lean proves the
deletion argument for arbitrary finite-measure regions and ordered triples
with repetitions. Pair optimality, the outside bound and the candidate gain
bound remain hypotheses. No prime-specific estimates are assumed as axioms.

Theorem simplex_volume proves SimplexVolumeInput for every dimension including
zero. The proof splits off coordinate zero using a measure-preserving equivalence,
applies Fubini to the indicator, and integrates the remaining power on the interval
from zero to the first axis intercept. cut_volume_from_product, cut_volume_from_prefix,
cut_volume_ratio and two_ramp_volume_ratio no longer take a volume hypothesis.
Multipliers.lean supplies the ramp identities for the multiplicative family.

Theorem bauer_maximum proves BauerMaximumInput. The compact set of maximizers
is an extreme subset, so an extreme point of it is extreme in the original set.
bound_from_extreme_points now requires just the usual geometric and functional
conditions. Tent.lean proves convexity and continuity of actual union volume.

Gap.lean proves the gap-closure proposition with d+1 prime. inverse_residues
constructs the permutation, integer_gap_optimum and lp_gap_optimum certify
attained minima for the actual congruence and strengthened LP. gap_product
proves the factorial identity. gap_closure gives the two union inequalities
for any nonempty finite family with entries in [1/d,1]. single_gap_identity
proves the singleton equality. gap_entry_bounds proves the required bounds
from the group conditions. Fractions are expressed as LP/IP, with the initial
relaxation value zero. The q=13 example is separate.

GeometricOverlap.lean proves geometric_overlap for positive vectors. The
intersection volume is at most the geometric mean of the two simplex volumes
times eta^|T| if the AM-GM factors on T are at most eta. FixedOverlap.lean now instantiates T and eta for all distinct
multipliers, as detailed below.

Remaining named inputs are MinimalityInput, BCDSZRearrangement, and
BVQuadratureInput. The radial and Fourier calculations, larger vertex enumerations
and the full classifications remain open. See the small orders below.

VertexTransfer.lean proves vertex_tuple_transfer. For a convex objective on
a product of convex hulls, suppose every vertex tuple scores at most M and
equality implies injectivity and range S. Then the same is true of every
tuple. At each position the set of entries satisfying the bound and equality
condition is convex. If an interior combination attains M, both endpoints
attain M. Two injective tuples with the same range that agree everywhere
else must coincide. Induction extends the bound one position at a time.
This proves the uniqueness transfer without assuming the tuple is extreme.
The vertex-level bound and equality condition remain problem-specific.

Augment.lean generalizes deletion to arbitrary finite budgets. For every
competitor B other than S with |B| <= |S| = |A|+1, augmentation_bound
proves U(B) <= U(A)+M from optimality of A and the outside bound M >= 0.
This one inequality gives optimality for a weak gain and uniqueness for
a strict gain. The theorem uses the candidate family as its index type.

Multipliers.lean uses n=q-k and r=k-1. multiplierCut evaluates the two
linear pieces at the least nonnegative residue of k*i. axis_permutation
proves the coordinate permutation, multiplier_product identifies both ramps
(in reverse order on the second piece), and multiplier_volume proves the
exact ratio to GMIC. multiplier_volume_limit transfers the scalar limit
to this ratio along every sequence with n tending to infinity and q prime.
This uses the residue form directly. It does not formalize equivalence to
fractional-part notation or prove extremality of the cuts.

Union volume and extreme optima (December 13, 2026)
--------------------------------------------------
Tent.lean defines unionScore on ordered tuples as the Lebesgue measure of
the actual union. For positive coefficients and k >= 1, tent_integral proves
that the integral of the largest positive slack on the orthant equals the
union volume divided by d+1. At levels 0<t<1 the superlevel set is precisely
the union dilated by 1-t. The proof uses the layer-cake formula, including
integrability and the treatment of endpoints. unionScore_convex and
unionScore_continuous prove the geometric conclusions of Theorem 3.1.
The expectation over uniform directions is a separate identity, still open.

UnionOpt.lean proves extreme_union_optimum for every nonempty compact family
of positive vectors. union_vertex_transfer specializes the convex hull
argument to this score. GroupOpt.lean proves nonemptiness, compactness and
strict positivity for the finite-prime group conditions, then applies the
existence theorem at every nonzero right-hand side. groupCuts uses nonzero
coordinates of normalized, nonnegative, subadditive symmetric profiles.
Their equivalence to minimal validity remains the named literature input.

Rigidity.lean proves union_sum_rigidity. If the maximizing extreme tuples
all have the same vector sum, every maximizer has extreme entries. The proof
uses the compact maximizing set twice, first for volume and then for the
norm of the deviation of the sum. Changing a nonextreme entry to either
endpoint would give two maximizing tuples with different sums.

Classification.lean applies this to uniqueness up to permutation for any
nonempty compact positive family and to the prime group conditions. Given
a feasible candidate C, prime_union_classification requires that every
extreme tuple scoring at least as well be a permutation of C. It deduces
the bound and the exact equality characterization over all feasible tuples,
including repetitions. The general comparisons for pairs, triples and quadruples remain open.


Exact small orders and positive marginal volume (December 2026)
---------------------------------------------------------------
All results below use the nonzero coordinates of groupProfiles under the
standard minimal-function conditions. No external vertex list or computed
volume appears in the hypotheses.

Tiny.lean proves OPT_k = 1 for q = 2, 3 and every k >= 1, including
attainment. Five.lean proves feasibility and completeness of the interval
of normalized rows at q = 5. It identifies the first three multipliers and
computes union volume for any nonempty selection by a determinant-one
shear. If l and u are the extreme values of the first coefficient the
score is 1/(12l) + 1/(12(1-u)). five_optimum gives the maximum 7/12 for
every k >= 2. five_optimal_iff and five_unique_pair give the complete
equality conditions, including arbitrary repetitions.

Saturation.lean proves gain_iff_outside_hull via finite-dimensional strict
separation. The old and new coefficient vectors must have the same sum.
group_row_sum derives this condition from symmetry. group_saturation_iff
characterizes saturation by inclusion of every extreme row. saturated_optimum
compares actual real-valued volumes across arbitrary budgets, with equality.
Growth.lean proves strictly positive real gain from each omitted extreme
row and strict improvement from k to k+1 given k+1 distinct extreme rows.

Seven.lean gives the full vertex set for q = 7 via a two-dimensional
quadrilateral. Lean checks feasibility, two triangular decompositions and
an exposing functional for each row. seven_optimal_iff proves the score bound
and equality criterion for all budgets relative to the four-vertex union.
seven_unique_quadruple proves uniqueness up to permutation.

Shear.lean proves that splitting the orthant along z_i = r z_j gives
two transformed union volumes whose sum is the original volume. The
transformations have determinant one. VolumeTree.sound proves that each
successful rational evaluation gives the real union volume for positive
rows. Each leaf checks containment in the simplex of a least row.

SevenVolumes.lean and SevenOptimal.lean check every nonempty subset of
the four vertices with kernel reduction. No external vertex or volume
file is needed. Under the group conditions at q = 7, seven_single_optimal,
seven_pair_optimal and seven_triple_optimal give 9/100, 277/2160 and
17/108 with uniqueness up to permutation. seven_multipliers identifies
the winning rows with multipliers 1, 2 and 3. seven_saturated_value gives
the upper bound 59/360 and equality exactly for tuples containing all
four vertices.

Order 11
--------
ElevenBase.lean proves the exact reduction to four free variables and
twelve inequalities. ElevenFaces.lean branches on active inequalities.
Each possible pattern is covered by a feasible listed row. The tight11
extrapolation argument forces an extreme point to equal that row.
ElevenVertices.lean proves the reverse inclusion by exposing each row
and proves distinctness. Saturation requires all 18 rows, uniquely up
to permutation at budget 18. The full union volume has no numerical
evaluation here.

ElevenVolumes.lean checks five rational volume trees. ElevenOptimal.lean
uses subadditivity of volume to exclude the other 148 distinct pairs and
checks repetitions separately. The unique single and pair optima under
the group conditions are 15625/20575296 and 599789/508032000, attained by
multiplier 1 and the pair of multipliers 1 and 2, respectively. No external
vertex file or solver is needed by Lean. Budgets 3 through 17 remain open
in the formalization at order 11.

Possible next step for order 11 (exploratory rational checks only)
-----------------------------------------------------------------
Using the zero-based indices in rows11, the candidate (0,2,6) has
reported volume 635727091/411505920000. An exploratory shear tree
uses 1085 leaves. For the competitors, write S_i for singleton volume
and U_ij for pair volume. Use the best of the bounds
  S_i + S_j + S_k,   U_ij + S_k,   U_ij + U_ik - S_i
over all permutations. The last bound follows since both pair unions
contain the i-th simplex. Exact rational tests exclude all other distinct
triples using only the five pair scores in ElevenVolumes and four further
pairs (0,9), (0,17), (2,6), (2,10). Repetitions are bounded by the pair
optimum. The extra volumes and the triple comparison still need Lean proofs.


General multiplier and optimality proofs (December 14, 2026)
------------------------------------------------------------
RampFeasible.lean proves nonnegativity, subadditivity and symmetry for
the two-ramp function. multiplier_feasible checks the group conditions
for all n > 0 and r >= 0, with multiplier r+1 and modulus n+r+1.
FixedOverlap.lean puts two such functions on the same Fin d domain and
checks the intersection estimate for all 1 <= j < k <= d at prime d+1.
The proof takes the first floor((d+1-k)/k) coordinates and uses a
cross-product inequality. It does not require a distance formula.

PairGain.lean and PairThreshold.lean prove second_cut_gain with no
outside-volume hypothesis. For n = q-2 >= 59 the first 29 factors in
the squared overlap bound are at most 8/9. The three entries immediately
after wraparound have residues 1, 3 and 5. Together these estimates
give overlap at most 7/200 of the first volume. The second volume is
strictly greater than 147/200 of the first and at most the first.

OptimalStep.lean proves prime_optimal_step for every budget. Starting
with an upper bound at the previous budget, it handles repetitions by
deleting duplicate rows, excludes outside extreme cuts by their single
volumes and applies the classification theorem to all feasible tuples.
OverlapStep.lean proves prime_overlap_step from pairwise intersection
bounds, an outside bound, a previous optimum and a strict numerical margin.

LargePair.lean combines these results at q >= 61. The remaining premise
in large_pair_from_outside is the 7/10 bound on extreme rows outside
the pair. The proof derives the singleton maximum internally. It needs
no assumption of pair optimality, attainment, or uniqueness. The missing
outside bound requires the extreme-competitor estimates in the manuscript.
The smaller orders 13 through 59 and the sharper estimates for later
budgets require separate work.
