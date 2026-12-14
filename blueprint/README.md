# Proof blueprint

[Overview](../README.md) · [Main statement](../verification/Paper.lean#L88-L95) · [Build and verification](../verification/README.md)

The map below follows the mathematical argument. Each link leads to the Lean declaration or its defining module. Arrows indicate the flow of the argument, with intermediate lemmas suppressed.

```mermaid
flowchart TD
  A["Angular folding"] --> B["Reduction to slopes between 1/2 and 1"]
  C["Localized energy and stopping"] --> D["Uniform shell bound"]
  E["Signed third moment"] --> F["Laplace transform"]
  F --> G["Support recovery"]
  H["Cubic Fourier estimate"] --> K["Exterior vanishing"]
  I["Finite interval certificates"] --> J["Reciprocal rate estimates"]
  J --> K
  B --> L["Order and limit"]
  D --> L
  G --> L
  K --> L
  L --> M["Asymptotic equivalence"]
  M --> N["Paper.main"]
  O["Series and decimal enclosure"] --> N
```

## 1. Normalize and fold

[Basic.lean](../lean/Favard/Basic.lean#L21-L51) defines the product of closed intervals and the mean orthogonal projection length. The alternative [paper formulation](../verification/Paper.lean#L66-L86) writes the second similarity as $x/4+3/4$ and takes the projection of the whole product. The theorem [`finite_folding`](../lean/Favard/FromBand.lean#L16) reduces the angular integral to one slope interval with a weight.

## 2. Find the leading contribution near slope $1/2$

* [Angular density convergence](../lean/Favard/AngularDensity.lean#L11) leads into the [localized second moment](../lean/Favard/LocalizedEnergy.lean#L10) and the [uniform shell bound](../lean/Favard/LocalizedEnergy.lean#L21).
* The [third moment through terminal depth](../lean/Favard/FinalReduction.lean#L49) controls a signed increment of the multiplicity. The [Laplace transform](../lean/Favard/FinalReduction.lean#L31) and [support recovery](../lean/Favard/FinalReduction.lean#L37) yield the [shell limit](../lean/Favard/FinalReduction.lean#L43). A doubling interval in the admissible range contributes the factor $(9/4)\log 2$ after normalization.

## 3. Control the exterior

Away from $1/2$ the proof combines the [cubic Fourier estimate](../lean/Favard/TripleFreezeExterior.lean#L66) with reciprocal bounds for the energy increments. See [strict positivity](../lean/Favard/InteriorPositive.lean#L108), [the interval assembly](../verification/Paper.lean#L34-L63) and [the reduction to exterior vanishing](../lean/Favard/FinalReduction.lean#L11).

The conditional theorem [`full_results_of_third_intervals`](../lean/Favard/ThirdCertificates.lean#L9) still expects three estimates. The three inputs are supplied in [`full_results`](../lean/Favard/Results.lean#L33-L34).

| Slope endpoints | Input |
| --- | --- |
| $13811/13837,\ 1535/1537$ | [Ordinary rate](../lean/Favard/Results.lean#L19) |
| $10363/10373,\ 15353/15367$ | [First inverse moment](../lean/Favard/ThirdGapBeforeInterior.lean#L11) |
| $2559/2561,\ 196579/196637$ | [Second inverse moment](../lean/Favard/Results.lean#L25) |

## 4. Identify the constant

[Results.lean](../lean/Favard/Results.lean#L33-L44) supplies the two-sided bound, limit and equivalence without any remaining interval hypotheses. [Series.lean](../lean/Favard/Series.lean#L39) rewrites the coefficient in the form printed in the paper. [Decimal.lean](../lean/Favard/Decimal.lean#L171) encloses it between two rational numbers. [Paper.main](../verification/Paper.lean#L88-L95) collects all four conclusions.

The continuous-test limits in Corollary 1.2 and the conditional law in Remark 6.2 are deductions in the paper. They have no separate declarations in this release.
