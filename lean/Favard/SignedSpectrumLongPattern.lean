import Favard.SignedSpectrumActive
import Favard.SignedSpectrumFrozenAverage
import Favard.SignedTripleFreezeAverage

/-! Combine the spatial freezing error and the signed Fourier estimate for one
long pattern, with the chart's actual Jacobian and finite word average. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

/-- This is the right side of `fixed_pattern_average` for the signed chart test. -/
def signedLongPatternMean (j s : ℕ) (w : ℝ → ℝ) (e₁ e₂ e₃ : Bool) : ℝ :=
  1/(16*kernelScale s) * ((Fintype.card (Pattern j s) : ℝ)⁻¹ * ∑ p : Pattern j s,
    ∫ v in Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1,
      signedChartTest (kernelScale (j+1)) (kernelScale s) (digitAxis p.1) (digitAxis p.2) w e₁ e₂ e₃ v)

private theorem expect_weighted {α : Type*} [Fintype α] (w : ℝ) (hw : (∑ _i : α, w) = 1)
    (f : α → ℝ) : (𝔼 i, f i) = ∑ i, w*f i := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hw
  have hn : (Fintype.card α : ℝ) ≠ 0 := by intro hc; rw [hc,zero_mul] at hw; norm_num at hw
  have he : w = (Fintype.card α : ℝ)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [hw,mul_inv_cancel₀ hn]
  rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,← he,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem signedLongPatternMean_reindex (j m b : ℕ) (w : ℝ → ℝ) (e₁ e₂ e₃ : Bool) :
    signedLongPatternMean j (m+b) w e₁ e₂ e₃ =
      (𝔼 p : SignedFrozenPrefix j m, 𝔼 t : SignedTailSample b b (j+1+b),
        ∫ v, signedChartTest (kernelScale (j+1)) (kernelScale (m+b))
          (digitAxis (signedPatternEquiv j m b (p,t)).1) (digitAxis (signedPatternEquiv j m b (p,t)).2)
          w e₁ e₂ e₃ v ∂signedUnitSquare)/(16*kernelScale (m+b)) := by
  have hm : signedUnitSquare = volume.restrict (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
    rw [signedUnitSquare,signedUnitMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [hm,signedLongPatternMean,signedPattern_average]
  simp_rw [expect_weighted _ (signedPrefixWeight_sum j m), expect_weighted _ (signedTailWeight_sum b b (j+1+b))]
  ring

/-- Equations (6)–(8), for one actual long pattern. The quantitative input on
active prefixes is precisely the window occupancy estimate at each angle. -/
theorem signedLongPattern_bound : ∃ K > 0,
    ∀ (j m b : ℕ) {M L C : ℝ}, 0 ≤ M → 0 ≤ L → 0 ≤ C →
    ∀ {w : ℝ → ℝ} {J I : Set ℝ}, Continuous w → (∀ z, |w z| ≤ M) →
    (∀ z v, |w z-w v| ≤ L*|z-v|) → J ⊆ Iic (1/2:ℝ) → (∀ z, w z ≠ 0 → z ∈ J) →
    MeasurableSet I → I ⊆ Set.Icc (1/4:ℝ) (3/4) →
    ∀ (e₁ e₂ e₃ : Bool), (e₁ = false ∨ e₃ = false) →
    let g := kernelScale (j+1)
    let d := kernelScale m
    let T := (4:ℝ)^b
    let D := (C/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)
    let A := fun p : SignedFrozenPrefix j m => SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) J
    let Z := fun p : SignedFrozenPrefix j m => zZero g (signedPrefixAxisX p) (signedPrefixAxisY p)
    d ≤ 64*T^(-3:ℝ) →
    (∀ p, A p → spreadWindow d (Z p) ⊆ I) →
    (∀ z ∈ I, (𝔼 p, spreadHit d (Z p) (A p) z) ≤ C*d^2) →
    |signedLongPatternMean j (m+b) w e₁ e₂ e₃| ≤
      D*((T/16)*(27*(L/2+M/8)*d+2592*M*d*T)+(K*M/64)*signedMollifierRadius T) := by
  obtain ⟨K,hK,hfrozen⟩ := signedChartFrozen_average
  refine ⟨K,hK,?_⟩
  intro j m b M L C hM hL hC w J I hw hwM hwL hJ hwJ hI hsub e₁ e₂ e₃ he
  let g := kernelScale (j+1)
  let d := kernelScale m
  let q := kernelScale (m+b)
  let T := (4:ℝ)^b
  let D := (C/2)*(4*cubicSpectrumConstant+(1+3072*Real.pi)/2)
  let A := fun p : SignedFrozenPrefix j m => SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) J
  let Z := fun p : SignedFrozenPrefix j m => zZero g (signedPrefixAxisX p) (signedPrefixAxisY p)
  change d ≤ 64*T^(-3:ℝ) → (∀ p, A p → spreadWindow d (Z p) ⊆ I) →
    (∀ z ∈ I, (𝔼 p, spreadHit d (Z p) (A p) z) ≤ C*d^2) →
    |signedLongPatternMean j (m+b) w e₁ e₂ e₃| ≤ _
  intro hscale hwin hocc
  obtain ⟨hg,hg'⟩ := scale_bounds j
  have hd : 0 < d := kernelScale_pos _
  have hq : 0 < q := kernelScale_pos _
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity [cubicSpectrumConstant_pos]
  have hd' : d ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hqd : q ≤ d := by
    change kernelScale (m+b) ≤ kernelScale m
    rw [signedTailScale]
    exact div_le_self hd.le (one_le_pow₀ (by norm_num))
  have hdq : d/q = T := by
    have h := signedTailScale m b
    change q = d/T at h
    rw [h]
    field_simp [hd.ne',hT.ne']
  have hMass := signedLowMass_active b (j+1) hg hg' (signedPrefixAxisX : SignedFrozenPrefix j m → Axis)
    signedPrefixAxisY A (fun p _ => (signedPrefixAxis_admissible p).1) (fun p _ => (signedPrefixAxis_admissible p).2)
    hd hC hscale hI hsub hwin hocc
  let B (p : SignedFrozenPrefix j m) := signedLowMass T (frozenTailCharacteristic b b (j+1+b) 1
    (-(1-g*r g (signedPrefixAxisX p) (signedPrefixAxisY p)))
    (-r g (signedPrefixAxisX p) (signedPrefixAxisY p)) (Z p))
  change (𝔼 p, if A p then d⁻¹*(1+B p) else 0) ≤ D at hMass
  have hact : (𝔼 p, (if A p then 1 else 0 : ℝ)) ≤ D*d := by
    calc
      _ ≤ 𝔼 p, d*(if A p then d⁻¹*(1+B p) else 0) := by
        simp_rw [Fintype.expect_eq_sum_div_card]
        apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        by_cases hp : A p
        · simp only [hp,ite_true,← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
          have hB : 0 ≤ B p := signedLowMass_nonneg _ _
          linarith only [hB]
        · simp [hp]
      _ ≤ D*d := by
        rw [← Finset.mul_expect,mul_comm D d]
        exact mul_le_mul_of_nonneg_left hMass hd.le
  let P := SignedFrozenPrefix j m
  let Q := SignedTailSample b b (j+1+b)
  let U (p : P) (t : Q) := ∫ v, signedChartTest g q (digitAxis (signedPatternEquiv j m b (p,t)).1)
    (digitAxis (signedPatternEquiv j m b (p,t)).2) w e₁ e₂ e₃ v ∂signedUnitSquare
  let V (p : P) (t : Q) := ∫ v, signedChartFrozenTest g q d (signedPrefixAxisX p) (signedPrefixAxisY p)
    (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare
  have hoff (p : P) (hp : ¬ A p) : (𝔼 t, V p t) = 0 := by
    have hz (t : Q) : V p t = 0 := by
      obtain ⟨hx,hy⟩ := signedPrefixAxis_admissible p
      obtain ⟨htx,hty⟩ := signedTail_unit t
      obtain ⟨heX,heY⟩ := signedPatternEquiv_axes p t
      have hx' := digitAxis_admissible (signedPatternEquiv j m b (p,t)).1
      have hy' := digitAxis_admissible (signedPatternEquiv j m b (p,t)).2
      rw [heX] at hx'
      rw [heY] at hy'
      exact (signedChartFreeze_off hg hg' hq hqd hd' hx hy htx hty hx' hy' hJ hwJ hp e₁ e₂ e₃).2
    simp_rw [hz]
    exact Fintype.expect_const _
  have hmain := hfrozen b (j+1) hg hg' hq hdq hM (signedPrefixAxisX : P → Axis) signedPrefixAxisY A
    (fun p _ => (signedPrefixAxis_admissible p).1) (fun p _ => (signedPrefixAxis_admissible p).2)
    w hwM (fun z hz => hJ (hwJ z hz)) e₁ e₂ e₃ he hoff hMass
  change |(𝔼 p, 𝔼 t, V p t)/(16*q)| ≤ (K*M/64)*signedMollifierRadius T*D at hmain
  have he := signedPatternFreeze_bound j m b hM hL hD hw hwM hwL hJ hwJ e₁ e₂ e₃ hact
  change |(𝔼 p, 𝔼 t, (U p t-V p t))/(16*q)| ≤ (D*d/(16*q))*(27*(L/2+M/8)*d+2592*M*d*(d/q)) at he
  rw [signedLongPatternMean_reindex]
  change |(𝔼 p, 𝔼 t, U p t)/(16*q)| ≤ _
  have heq : (𝔼 p, 𝔼 t, U p t)/(16*q) = (𝔼 p, 𝔼 t, (U p t-V p t))/(16*q)+(𝔼 p, 𝔼 t, V p t)/(16*q) := by
    simp_rw [Finset.expect_sub_distrib]
    ring
  rw [heq]
  refine ((abs_add_le _ _).trans (add_le_add he hmain)).trans_eq ?_
  rw [show D*d/(16*q) = D*(d/q)/16 by ring, hdq]
  ring

end Favard.TripleGeometry
