# Verification

[Project](../README.md) · [Proof blueprint](../blueprint/README.md)

## Source and arithmetic

The directory `lean/` contains the proof and the pinned toolchain and dependencies. The directory `computation/` contains the finite input data and scripts used to check it.

From the repository root, using Python 3.10 or later, run

```sh
python3 -B verification/check.py .
```

This checks the coefficient by rational arithmetic and compares 31,475 Lean files with [the source manifest](closure.tsv). The manifest counts the local import closure of `Favard`, including its root. Source hashes do not establish the origin of precompiled objects.

## Theorem and axiom checks

The main theorem is [Favard.Paper.main](Paper.lean#L88-L95). Start in the root of a fresh checkout with the pinned toolchain and no external object overlay.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
sh scripts/check_results.sh
lake env lean -j1 -DElab.async=false ../verification/Paper.lean
lake env lean -j1 -DElab.async=false ../verification/Axioms.lean
```

The first script builds the import closure of `Favard.Results` and checks [an independent statement](../lean/Checks/Original.lean). [Paper.lean](Paper.lean) includes the projection in the notation of the paper. [Axioms.lean](Axioms.lean) prints the transitive axioms of the five final declarations.

The [recorded axiom check](axioms.txt) used precompiled imports and reported only `propext`, `Classical.choice` and `Quot.sound`. The verification records also include fresh replays for `Checks.AnalyticCore` and `Favard.Decimal` and a replay of the final module against its imports.

## Whole-project verification

A clean build and fresh replay of the entire certificate collection remain unverified. The following procedure requests both, including the extra modules imported by `Favard`. Use another fresh checkout and start at its root.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build '+Favard:olean'
lake env leanchecker --fresh Favard
```

The bundled checker uses Lean's kernel. See [verify.sh](../lean/scripts/verify.sh) for the additional data and statement checks. The [Lean project notes](../lean/README.md#verification) describe the alternative build targets.
