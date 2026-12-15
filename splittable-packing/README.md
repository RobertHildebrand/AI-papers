# One price comparison improves stability in integer-splittable bin packing games

Robert Hildebrand · OpenAI Codex

AI-generated working draft, pending independent review · December 2026

[Paper](main.pdf) · [LaTeX](main.tex) · [Code and certificates](computations.tar.xz) · [BibTeX](citation.bib) · [Catalog entry](https://roberthildebrand.github.io/AI-papers/#splittable-packing)

When players share the cost of each bin in proportion to their contributions, can we minimize total cost and still limit what any one player could save by moving? All guarantees assume positive prices, common integer capacity and integral splitting. Each factor compares the current payment with the least possible payment against fixed opponents.

| Setting | Guarantee | Paper |
|---|---|---|
| Only the price order is available | 17/15, sharp | Sections 3, 6–13 |
| One additional adjacent-price comparison | 9/8 | Sections 6–13 |
| At most two bins after taking demand remainders | Exact | Sections 4–4.1 |
| Capacity at most seven with a linear price comparison | Exact | Section 6 |
| Capacity at most twenty | 40/37, sharp for this class | Sections 5 and 14 |
| Prescribed stages of parallel links | Stage guarantees compose | Section 15 |

The best unrestricted price-aware guarantee remains between 40/37 and 9/8. No claim of optimality is made for 9/8.

## Verification

Extract computations.tar.xz and read code/README.md. The following commands run the examples.

    tar -xf computations.tar.xz
    cd code
    python3 solve.py

The two-bin proof is analytic. The other upper bounds use finite matrices, and the unrestricted proof also uses exact integer-set operations in isl. The certificate checkers, scripts that found the matrices, and reference logs are included. No part is formalized in Lean.

This project extends the September 2026 draft by Bainian Hao, Hyunwoo Lee, Robert Hildebrand and Carla Michini. The paper describes the earlier contributions in Sections 2 and 15. Robert Hildebrand directed this investigation. OpenAI Codex proposed the arguments and prepared the text and code.
