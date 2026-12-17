# Lot streaming literature review
17 December 2026

## Claim assessment

**Established before this draft.** Continuous fixed-count structure and rotation have close precedents. The multiple-lot 1+2 layout is also established. Avoid priority claims for the layout, fixed-count recurrence, or the general idea of dynamic programming for integer sublots.

**Strongest candidates for a contribution.** The capacity argument works across assignments. It proves discrete convexity, which the 2024 paper explicitly posed as a conjecture. For unrestricted integer sizes with a common removal on the single first machine, the floor recurrence plus the shift inequality tests all admissible counts at once. The reduced search takes a number of slot updates linear in the count cap per bisection step. The cap is important for the complexity statement. The procedure is pseudo-polynomial for binary input.

**Complexity contribution.** The proof for several products is interesting specifically because every product has unit volume, the stage-one speed is common, there is just one common removal time, and even arbitrarily small positive real sublots are allowed. The two hardness claims use a removal time that depends on the source instance. They do not establish hardness for every fixed removal time. They also do not classify the bit complexity of the one-product problem.

## Closest literature and differences

1. [Singh, Sarin and Cheng, JGO 2024](https://doi.org/10.1007/s10898-023-01354-0) and the [open text](https://d-nb.info/1324398779/34). Same shop, removal placement and objective. See the text following Theorem 4 for the convexity conjecture, the discrete heuristic and Section 4 for the half-lot cap. Their invocation of Gupta by generalization does not supply a reduction with identical items and freely chosen sublot sizes. A pseudo-polynomial algorithm alone leaves weak NP-hardness possible.
2. [Cheng, Sarin and Singh, JGO 2016](https://doi.org/10.1007/s10898-015-0298-z). Direct 1+2 predecessor. Attribute the special case.
3. [Liu, EJOR 2008](https://doi.org/10.1016/j.ejor.2006.06.066). Reverse m-to-one configuration. Continuous rotation is a prior result. A time reversal must track which machine incurs the setup, whether it is anticipatory, and whether parallel-stage setup is also present.
4. [Zhang, Liu and Linn, 2003](https://ijoqm.org/papers/9-1-4-p.pdf). Reverse integer configuration. Equal sublots receive special treatment, and the general methods are heuristics. This is a relevant comparison for an exact general-size procedure.
5. [Alfieri, Glass and van de Velde, 2012](https://doi.org/10.1080/0740817X.2011.649384) and [abstract](https://repub.eur.nl/pub/76422). Exact cubic dynamic programming for the discrete two-machine problem with attached setups. No novelty assertion for integer algorithms generally or the one-machine-per-stage setting.
6. [Cheng and Sarin, IFAC 2013](https://doi.org/10.3182/20130619-3-RU-3018.00310). The abstract treats multiple lots with two parallel machines and reports heuristic methods for two objectives. It is essential prior art for the model. The abstract does not resolve the restricted decision equivalence.
7. [Lu et al., Sensors 2023](https://doi.org/10.3390/s23052808). Intermingled sublots in a more general shop with sequence-dependent setups. A general scheduling hardness statement cannot be specialized without checking the restrictions.
8. [Singh, Virginia Tech dissertation, 2019](https://vtechworks.lib.vt.edu/handle/10919/91466). Background on the single-lot formulation and development of the algorithms preceding the journal publication.

## Search record and limits

Searched the public scholarly web with variants of 1+m, 1+2, m−1, single-job, multiple-lot, integer and discrete sublots, continuous splitting, attached setup, removal time, convexity, exact algorithms, hybrid flow shop and 3-Partition. Checked the 2024 article text, its accessible PDF tables, the older reverse-layout paper, and abstracts and indexing records for related work. This is a targeted search. Some publications were available only through abstracts or citation excerpts. It does not establish priority against all databases, unpublished work, or formulations under different terminology.

**Recommended positioning.** State the convexity proof as answering Singh, Sarin and Cheng. State the deadline algorithm, gap and restricted hardness theorems precisely. Avoid a blanket first-ever claim.
