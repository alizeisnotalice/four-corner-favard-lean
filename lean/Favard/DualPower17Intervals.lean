import Favard.DualPower17BlockAssembly

/-! Combine certified inverse moments at the common rate on closed slope intervals. -/
noncomputable section
open MeasureTheory Set

namespace Favard.DualPower17

def IntervalMoment (a b ρ ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ, 3*z ∈ Icc a b → ∀ n : ℕ,
    IntegrableOn (fun x => (frozenTail n z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
    (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹^(17/8:ℝ)) ≤ K*ρ^n

theorem IntervalMoment.ofScaled {a b d ρ σ ε : ℝ} (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hρσ : ρ ≤ σ) (h : ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ {z : ℝ | d*(3*z) ∈ Icc a b}, ∀ n : ℕ,
        IntegrableOn (fun x => (frozenTail n z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
        (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹^(17/8:ℝ)) ≤ K*ρ^n) :
    IntervalMoment (a/d) (b/d) σ ε := by
  obtain ⟨K,hK,hKmom⟩ := h
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hscaled : d*(3*z) ∈ Icc a b := by
    constructor
    · rw [mul_comm]
      exact (div_le_iff₀ hd).mp hz.1
    · rw [mul_comm]
      exact (le_div_iff₀ hd).mp hz.2
  obtain ⟨hint,hbound⟩ := hKmom z hscaled n
  exact ⟨hint,hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρσ n) hK)⟩

theorem IntervalMoment.join {a b c d ρ ε : ℝ} (hcb : c ≤ b) (hρ : 0 ≤ ρ)
    (h₁ : IntervalMoment a b ρ ε) (h₂ : IntervalMoment c d ρ ε) :
    IntervalMoment a d ρ ε := by
  obtain ⟨K₁,hK₁,h₁⟩ := h₁
  obtain ⟨K₂,hK₂,h₂⟩ := h₂
  refine ⟨max K₁ K₂,hK₁.trans (le_max_left _ _),?_⟩
  intro z hz n
  by_cases hb : 3*z ≤ b
  · obtain ⟨hint,hbound⟩ := h₁ z ⟨hz.1,hb⟩ n
    exact ⟨hint,hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ _))⟩
  · obtain ⟨hint,hbound⟩ := h₂ z ⟨hcb.trans (le_of_not_ge hb),hz.2⟩ n
    exact ⟨hint,hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ _))⟩

theorem IntervalMoment.restrict {a b c d ρ ε : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (h : IntervalMoment a b ρ ε) : IntervalMoment c d ρ ε := by
  obtain ⟨K,hK,hKmom⟩ := h
  exact ⟨K,hK,fun z hz n => hKmom z ⟨hac.trans hz.1,hz.2.trans hdb⟩ n⟩

end Favard.DualPower17
