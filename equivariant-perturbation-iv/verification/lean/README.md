# Replaying the Lean proof

Lean checks the main equivalence under four explicit literature hypotheses. The finite-witness theorem uses only the convex-domain interval lemma. The [companion](../../lean-verification-companion.pdf) explains the hypotheses and the [correspondence review](CORRESPONDENCE-REVIEW.txt) maps the proof to the manuscript.

With Elan installed, run these commands in this directory using the committed toolchain and dependency manifest.

```sh
lake exe cache get
lake build
```

[ManuscriptMain.lean](Equivariant/ManuscriptMain.lean) states the main result. [Equivariant.lean](Equivariant.lean) imports all 142 modules and requests 145 axiom reports. The October verification used cached dependencies. See [STATUS.txt](STATUS.txt) for the recorded checks and scope.
