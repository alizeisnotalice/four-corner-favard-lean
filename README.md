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

## Build the Lean files

Install [Lean with elan](https://lean-lang.org/install/). From the repository root run

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
sh scripts/check_results.sh
lake env lean -j1 -DElab.async=false ../verification/Paper.lean
lake env lean -j1 -DElab.async=false ../verification/Axioms.lean
```

The project pins [Lean 4.36.0](lean/lean-toolchain) and [Mathlib](lean/lake-manifest.json). Keep the sibling directory `computation` in place. The full import tree includes 31,475 local Lean files and the build can take many hours. For a quick arithmetic and source check without building Lean, run `python3 -B verification/check.py .` **from the repository root**.

## Authors and citation

The authors are listed alphabetically by surname. [CITATION.cff](CITATION.cff) contains the citation for this software release.

Generative AI tools assisted with mathematical derivations, certificate generation, Lean formalization, manuscript preparation and verification scripts. The authors take responsibility for the work.
