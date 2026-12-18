# The exact asymptotic for the Favard length of the four-corner Cantor set

**Yibo Peng**¹, **Haotian Tang**¹ and **Zhihao Zheng**²

¹ School of Mathematical Sciences, Beijing Normal University, Beijing, China  
² School of Physics and Astronomy, Beijing Normal University, Beijing, China

[Main theorem](lean/Favard/Results.lean#L33-L44) · [Paper statement](verification/Paper.lean#L66-L100) · [Proof blueprint](blueprint/README.md) · [Verification](verification/README.md) · [Citation](CITATION.cff)

This repository contains the Lean 4 formalization accompanying the paper of the same title. Start with [the definitions](lean/Favard/Basic.lean#L21-L51) and [the final assembly](lean/Favard/Results.lean).

## The theorem

Start with the unit interval. At each step retain the left and right quarters of every interval. Write $C_n$ for the resulting set after $n$ steps and $F_n$ for the mean length of the orthogonal projections of $C_n\times C_n$ over angles in $[0,\pi]$, normalized by $1/\pi$. Then

$$
F_n\sim \mathcal C\,\frac{\log n}{n},
\qquad
\mathcal C=\frac{18}{\pi}\sum_{j=0}^{\infty}
\frac{8^{-j}}{(1+16^{-j}/4)^{3/2}}.
$$

The logarithm is natural. The declaration [`Favard.Paper.main`](verification/Paper.lean#L88-L96) combines the limit, the asymptotic equivalence, the two-sided bounds for every $n\ge 2$, and the strict enclosure

$$
4.90166747677412907822 < \mathcal C < 4.90166747677412907823.
$$

## Read the proof

* [Proof blueprint](blueprint/README.md) maps the argument to the declarations and explains where the last three interval estimates enter.
* [Statement in the notation of the paper](verification/Paper.lean) identifies the projection and coefficient used above with the definitions in Lean.
* [Verification guide](verification/README.md) distinguishes the recorded Lean checks from a full clean build and fresh replay, which remain unverified.

## Reproduce the Lean checks

[Paper, version 2](https://hexagonmath.org/2612.01998v2) ·
[Pinned Lean sources: 8d365db](https://github.com/alizeisnotalice/four-corner-favard-lean/tree/8d365dbafa154e08b92c37f61758d6128f1f98c9)

Install Git, Python 3.10+ and [Lean with elan](https://lean-lang.org/install/).
Paste this block into a POSIX shell from a directory without a
`favard-lean-replay` checkout. It checks the exact public revision even
if the default branch has moved.

```sh
(
  set -eu
  unset LEAN_PATH LEAN_SRC_PATH
  export LEAN_NUM_THREADS=1
  rev=8d365dbafa154e08b92c37f61758d6128f1f98c9
  git clone --depth 1 https://github.com/alizeisnotalice/four-corner-favard-lean.git favard-lean-replay
  cd favard-lean-replay
  git cat-file -e "$rev^{commit}" || git fetch --depth 1 origin "$rev"
  git checkout --detach "$rev"
  python3 -B verification/check.py .
  cd lean
  lake exe cache get
  sh scripts/check_results.sh
  lake env lean -j1 -DElab.async=false ../verification/Paper.lean
  lake env lean -j1 -DElab.async=false ../verification/Axioms.lean
)
```

The block checks the source hashes and coefficient arithmetic, builds
the main theorem from the project's sources using the pinned Mathlib
dependency cache, compares an independently transcribed statement, and
prints the theorem's transitive axioms. No separately supplied Favard
object files are used. This command targets the theorem summarized
above; it is not a check of the paper's separate directional-limit
statement. See the [verification guide](verification/README.md) for the
recorded checks and the additional whole-package kernel replay. A full
clean replay has not yet been confirmed. The build may take many hours.

## Authors and citation

The authors are listed alphabetically by surname. [CITATION.cff](CITATION.cff) contains the citation for this software release.

Generative AI tools assisted with mathematical derivations, certificate generation, Lean formalization, manuscript preparation and verification scripts. The authors take responsibility for the work.
