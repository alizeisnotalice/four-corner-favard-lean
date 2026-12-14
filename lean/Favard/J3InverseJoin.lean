import Favard.CoarseTangent36841.Coverage

/-! Join the verified third-gap inverse-moment intervals at their overlap. -/
noncomputable section
open Set MeasureTheory
namespace Favard.J3InverseJoin

def InverseMomentOn (ε grid lower upper rate : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ {z : ℝ | grid * (3*z) ∈ Icc lower upper}, ∀ n : ℕ,
    IntegrableOn (fun x => (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
    (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹ ^ (17/8:ℝ)) ≤ K * rate ^ n

theorem increaseRate {ε grid lower upper ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ)
    (cert : InverseMomentOn ε grid lower upper ρ) : InverseMomentOn ε grid lower upper σ := by
  obtain ⟨K, hK, cert⟩ := cert
  refine ⟨K, hK, ?_⟩
  intro z hz n
  obtain ⟨hint, hbound⟩ := cert z hz n
  exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h n) hK)⟩

theorem join {ε grid lower upper lower' upper' ρ : ℝ} (hρ : 0 ≤ ρ)
    (hoverlap : lower' ≤ upper)
    (left : InverseMomentOn ε grid lower upper ρ)
    (right : InverseMomentOn ε grid lower' upper' ρ) :
    InverseMomentOn ε grid lower upper' ρ := by
  obtain ⟨L, hL, left⟩ := left
  obtain ⟨R, hR, right⟩ := right
  refine ⟨max L R, hL.trans (le_max_left _ _), ?_⟩
  intro z hz n
  change lower ≤ grid * (3*z) ∧ grid * (3*z) ≤ upper' at hz
  by_cases h : grid * (3*z) ≤ upper
  · obtain ⟨hint, hbound⟩ := left z ⟨hz.1, h⟩ n
    exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ _))⟩
  · obtain ⟨hint, hbound⟩ := right z ⟨hoverlap.trans (le_of_not_ge h), hz.2⟩ n
    exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ _))⟩

theorem row42982_to_archived {ε : ℝ}
    (row : InverseMomentOn ε 28672 42982 42983 (119019/100000)) :
    InverseMomentOn ε 368640 (3868380/7) (3868470/7) (119029/100000) := by
  apply increaseRate (ρ := (119019/100000:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨K, hK, row⟩ := row
  refine ⟨K, hK, ?_⟩
  intro z hz n
  change 3868380/7 ≤ (368640:ℝ) * (3*z) ∧ (368640:ℝ) * (3*z) ≤ 3868470/7 at hz
  apply row z _ n
  change 42982 ≤ (28672:ℝ) * (3*z) ∧ (28672:ℝ) * (3*z) ≤ 42983
  constructor <;> linarith [hz.1, hz.2]

theorem extendThrough42982 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (row : InverseMomentOn ε 28672 42982 42983 (119019/100000)) :
    InverseMomentOn ε 368640 552620 (3868470/7) (119029/100000) :=
  join (by norm_num) (by norm_num) (CoarseTangent36841.firstTenInverseMoment hε hε')
    (row42982_to_archived row)

#print axioms extendThrough42982
end Favard.J3InverseJoin
