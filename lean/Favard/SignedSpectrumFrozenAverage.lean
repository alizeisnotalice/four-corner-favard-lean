import Favard.SignedSpectrumLink

/-! Sum the signed frozen contribution before taking its absolute value. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

/-- Averaging (8) inside the actual pattern normalization. The active
frequency-mass bound is the conclusion of (7). -/
theorem signedChartFrozen_average : ∃ K > 0,
    ∀ {ι : Type} [Fintype ι] (b k : ℕ) {g q d M D : ℝ},
    0 < g → g ≤ 1/4 → 0 < q → d/q = (4:ℝ)^b → 0 ≤ M →
    ∀ (x y : ι → Axis) (A : ι → Prop),
    (∀ i, A i → (x i).Admissible g) → (∀ i, A i → (y i).Admissible g) →
    ∀ (w : ℝ → ℝ), (∀ z, |w z| ≤ M) → (∀ z, w z ≠ 0 → z ≤ 1/2) →
    ∀ (e₁ e₂ e₃ : Bool), (e₁ = false ∨ e₃ = false) →
    (∀ i, ¬ A i → (𝔼 t : SignedTailSample b b (k+b),
      ∫ v, signedChartFrozenTest g q d (x i) (y i) (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare) = 0) →
    (𝔼 i, if A i then d⁻¹*(1+signedLowMass ((4:ℝ)^b)
      (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g (x i) (y i)))
        (-r g (x i) (y i)) (zZero g (x i) (y i)))) else 0) ≤ D →
    |(𝔼 i, 𝔼 t : SignedTailSample b b (k+b),
      ∫ v, signedChartFrozenTest g q d (x i) (y i) (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare)/(16*q)| ≤
      (K*M/64)*signedMollifierRadius ((4:ℝ)^b)*D := by
  obtain ⟨K,hK,hbound⟩ := signedChartFrozen_bound
  refine ⟨K,hK,?_⟩
  intro ι _ b k g q d M D hg hg' hq hdq hM x y A hx hy w hw hw' e₁ e₂ e₃ hsign hzero hMass
  let T := (4:ℝ)^b
  let u := signedMollifierRadius T
  let F (i : ι) : ℝ := 𝔼 t : SignedTailSample b b (k+b),
    ∫ v, signedChartFrozenTest g q d (x i) (y i) (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare
  let B (i : ι) := signedLowMass T
    (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g (x i) (y i))) (-r g (x i) (y i)) (zZero g (x i) (y i)))
  have hT : 0 < T := by dsimp [T]; positivity
  have hqd : d = T*q := (div_eq_iff hq.ne').1 hdq
  have hd : 0 < d := hqd.symm ▸ mul_pos hT hq
  have hu : 0 ≤ u := by dsimp [u,signedMollifierRadius]; positivity
  have hpoint (i : ι) : |F i/(16*q)| ≤ (K*M/64)*u*(if A i then d⁻¹*(1+B i) else 0) := by
    by_cases ha : A i
    · rw [if_pos ha]
      let z := zZero g (x i) (y i)
      have hangle := (parameter_bounds hg hg' (hx i ha) (hy i ha)).2.1
      have hS₀ := (parameter_bounds hg hg' (hx i ha) (hy i ha)).1.1
      have hS : 0 < S g (x i) (y i) := by linarith only [hS₀]
      have hF := signedChartFrozen_expect b k g q d (x i) (y i) hdq w e₁ e₂ e₃
      change F i = (w z/S g (x i) (y i)/T)*signedChartFrozen b k g q (x i) (y i) e₁ e₂ e₃ (chartPulseParameter z) at hF
      by_cases hz : w z = 0
      · rw [hF,hz,zero_div,zero_div,zero_mul,zero_div,abs_zero]
        have hB : 0 ≤ B i := signedLowMass_nonneg _ _
        positivity
      have hp : chartPulseParameter z ∈ Set.Icc (0:ℝ) (1/4) := by
        have hz₁ : 1/3 ≤ z := hangle.1
        have hz₂ := hw' z hz
        unfold chartPulseParameter
        exact ⟨by linarith only [hz₁],by linarith only [hz₂]⟩
      have hb := hbound b k hg hg' q (hx i ha) (hy i ha) e₁ e₂ e₃ hsign hp
      change |signedChartFrozen b k g q (x i) (y i) e₁ e₂ e₃ (chartPulseParameter z)| ≤ K*u*(1+B i) at hb
      have hwT : |w z/S g (x i) (y i)/T| ≤ M/(4*T) := by
        rw [abs_div, abs_div, abs_of_pos hT, abs_of_pos hS, div_mul_eq_div_div]
        apply div_le_div_of_nonneg_right _ hT.le
        exact (div_le_div_of_nonneg_right (hw z) hS.le).trans
          (div_le_div_of_nonneg_left hM (by norm_num) hS₀)
      rw [hF,abs_div,abs_of_pos (show 0 < 16*q by positivity),abs_mul]
      refine (div_le_div_of_nonneg_right (mul_le_mul hwT hb (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
      rw [hqd]
      field_simp [hT.ne',hq.ne'] <;> ring
    · rw [if_neg ha,show F i = 0 from hzero i ha,zero_div,abs_zero,mul_zero]
  have hmean : |𝔼 i, F i/(16*q)| ≤ 𝔼 i, (K*M/64)*u*(if A i then d⁻¹*(1+B i) else 0) := by
    simp only [Fintype.expect_eq_sum_div_card,abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ Fintype.card ι by positivity)]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hpoint i)) (by positivity)
  change |(𝔼 i, F i)/(16*q)| ≤ (K*M/64)*u*D
  rw [show (𝔼 i, F i)/(16*q) = 𝔼 i, F i/(16*q) by simp only [div_eq_mul_inv,Finset.expect_mul]]
  refine hmean.trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left hMass (by positivity)

end Favard.TripleGeometry
