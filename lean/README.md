# Four-corner Favard length in Lean 4

[Results.lean](Favard/Results.lean) proves both statements in
[Basic.lean](Favard/Basic.lean) without additional hypotheses. The
normalization is the mean Lebesgue length of the orthogonal projection
over angles from zero to π. The logarithm is natural.

| Declaration | Conclusion |
| --- | --- |
| `Favard.favard_order` | Two positive constant bounds times log n / n for every integer n ≥ 2 |
| `Favard.favard_limit` | n Fₙ / log n tends to the exact series constant |
| `Favard.favard_asymptotic` | Fₙ is asymptotically equivalent to C log n / n |
| `Favard.coefficient_decimal` | 4.90166747677412907822 < C < 4.90166747677412907823 |

[Series.lean](Favard/Series.lean) gives the positive-exponent form
of the constant and its tail bound. [Decimal.lean](Favard/Decimal.lean)
bounds 26 terms by squaring rational endpoints. Lean checks these inequalities,
the tail and both bounds for π. The witness generator uses integer square roots.

[ThirdCertificates.lean](Favard/ThirdCertificates.lean) is the conditional
step immediately before the conclusion. The ordinary estimate follows by
joining four blocks. The two inverse moments of order 17/8 use seven blocks
with growth bounded by 1191/1000. The proof of `Favard.full_results` supplies
all three arguments explicitly.

[Original.lean](Checks/Original.lean) defines the Cantor recursion separately
using a translation by 3/4, writes out the projected image and uses the
positive-exponent series. It derives all three asymptotic statements in this
notation.

## Verification

Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
are pinned. Run these commands from the Lean project directory with the
locked dependencies. A clean checkout may need `lake exe cache get` for
Mathlib. Keep the sibling `computation` directory for the source cross-checks.

```sh
sh scripts/check_core.sh
sh scripts/check_results.sh
FRESH_REPLAY=0 sh scripts/verify.sh
```

The first command builds a smaller analytical target and replays it from
an empty kernel environment. The second builds the main theorem with its
concrete rows and checks the separate geometric statement. It also accepts
a trusted directory of previously compiled Lean objects as its only argument.
The last command checks the project root, the public declarations, independent
statements and the source data. Set `AUDIT_RUNNER` to the LeanTheoremAudit
`scripts/run_theorem_audit.sh` to run the additional type and axiom comparisons.
The public theorem audit permits only `propext`, `Classical.choice` and `Quot.sound`.

The full project contains tens of thousands of modules. A source build can
take many hours. Use `LEAN_NUM_THREADS=1` or `SEQUENTIAL=1` to reduce parallel
work. Omitting `FRESH_REPLAY=0` also requests a separate
`lake env leanchecker --fresh Favard` replay of the entire import tree,
including Mathlib and every concrete certificate.
