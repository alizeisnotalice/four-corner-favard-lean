import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter
namespace Paper

def signedThird : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) → ∀ i < n,
        (∫ t in (1/2+a)..(1/2+2*a), ∫ x in Icc (0:ℝ) 1,
          |Z (i+1) t x - Z i t x|^3) / a ≤ C*(a+(i:ℝ)*a^3)

def signedThirdInclusive : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) → ∀ i ≤ n,
        (∫ t in (1/2+a)..(1/2+2*a), ∫ x in Icc (0:ℝ) 1,
          |Z (i+1) t x - Z i t x|^3) / a ≤ C*(a+(i:ℝ)*a^3)

def terminalLaplace : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      let a := (1/2:ℝ)^(k+2)
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a),
          |(n:ℝ)*tilt t*survivalTransform n t
            (1-Real.exp (-(A/((n:ℝ)*tilt t)))) - A/(1+A)|) ≤ ε*a

def normalizedSupport : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      let a := (1/2:ℝ)^(k+2)
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a),
          |(n:ℝ)*tilt t*hit t n - 1|)/a ≤ ε

def dyadicShellCoefficient : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n:ℝ)^(-1+γ) ≤ (1/2:ℝ)^(k+2) → (1/2:ℝ)^(k+2) ≤ (n:ℝ)^(-γ) →
        |(n:ℝ)*(∫ t in (1/2+(1/2:ℝ)^(k+2))..(1/2+(1/2:ℝ)^(k+1)),
            projLength n 1 t) - (9/4)*Real.log 2| ≤ ε

def realTerminalLaplace : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a),
          |(n:ℝ)*tilt t*survivalTransform n t
            (1-Real.exp (-(A/((n:ℝ)*tilt t)))) - A/(1+A)|) ≤ ε*a

def realNormalizedSupport : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), |(n:ℝ)*tilt t*hit t n - 1|) ≤ ε*a

def realShellCoefficient : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        |(n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), projLength n 1 t) - (9/4)*Real.log 2| ≤ ε

def remainingRate : Prop :=
  (∀ a : ℝ, 1/2 < a → a < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a 1) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a 1), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
        energy j t / energyIncrement k t ≤ C*(1+j+W t)) → OrderStatement ∧ LimitStatement

def firstSlopePiece : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(821/1099), projLength n 1 t) ∧
    (n:ℝ)*(∫ t in (1/2:ℝ)..(821/1099), projLength n 1 t) ≤ C*Real.log n

def firstGapInverse : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ Icc (59236/138240:ℝ) (59256/138240), ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^5) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^5) ≤ C * (23/10:ℝ)^b

def remainingPieces : Prop :=
  exteriorRateBound (821/1099) (14809/19751) →
    exteriorRateBound (14809/19751) (118511/157969) →
    exteriorRateBound (118511/157969) (45989/46171) →
    exteriorRateBound (45989/46171) (6899/6925) →
    exteriorRateBound (6899/6925) (27631/27665) →
    exteriorRateBound (27631/27665) (138221/138259) →
    exteriorRateBound (138221/138259) 1 → OrderStatement ∧ LimitStatement

def exactCoefficient : Prop :=
  coefficient = 18/Real.pi * ∑' l : ℕ, (8:ℝ)⁻¹^l / (1+(16:ℝ)⁻¹^l/4)^(3/2:ℝ)
end Paper

#audit_theorem Favard.shellStepThirdMoment_actual against Paper.signedThird
#audit_theorem Favard.shellStepThirdMoment_through_terminal_actual against Paper.signedThirdInclusive
#audit_theorem Favard.terminalShellLaplaceLaw_actual against Paper.terminalLaplace
#audit_theorem Favard.normalizedShellRecovery_actual against Paper.normalizedSupport
#audit_theorem Favard.mainShellLimit_actual against Paper.dyadicShellCoefficient
#audit_theorem Favard.terminalShellLaplaceLaw_real_actual against Paper.realTerminalLaplace
#audit_theorem Favard.normalizedShellRecovery_real_actual against Paper.realNormalizedSupport
#audit_theorem Favard.mainShellLimit_real_actual against Paper.realShellCoefficient
#audit_theorem Favard.full_results_of_rates against Paper.remainingRate
#audit_theorem Favard.certified_slopeOrderThrough_821_1099 against Paper.firstSlopePiece
#audit_theorem Favard.LaggedInverse.inverseFifthEnlarged against Paper.firstGapInverse
#audit_theorem Favard.full_results_of_remaining_exterior_pieces against Paper.remainingPieces
#audit_theorem Favard.round18_coefficient_formula against Paper.exactCoefficient
