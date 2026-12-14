import Favard.LaggedCoarsePositiveSound

/-! The finite weighted adjoint inequality for continuous spatial arguments. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Favard.LaggedCoarsePositive

def spatialCoeff (r : Witness) (p s : Digit → ℝ) (x : ℝ) : ℝ :=
  r.stepWeight x * (transfer p s r.env.profile x / r.env.profile x)^r.exponent

theorem Witness.stepWeight_measurable (r : Witness) : Measurable r.stepWeight :=
  (measurable_of_countable (f := fun j : ℤ => (r.weight j:ℝ))).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))

theorem Witness.stepWeight_nonneg (r : Witness) (x : ℝ) : 0≤r.stepWeight x := by
  unfold Witness.stepWeight; positivity

theorem Witness.stepWeight_bdd (r : Witness) (x : ℝ) : r.stepWeight x ≤ 4294967296 := by
  unfold Witness.stepWeight Witness.weight
  split
  · exact_mod_cast (Nat.mod_lt _ (by decide : 0<4294967296)).le
  · norm_num

theorem Checks.stepWeight_ge_one {r : Witness} (hc : Checks r) (x : ℝ) : 1 ≤ r.stepWeight x := by
  let j := ⌊(R:ℝ)*x⌋
  change (1:ℝ) ≤ (r.weight j:ℝ)
  by_cases hj : edgeIndex j<R
  · have hj₀ : -(R:ℤ) ≤ j := by unfold edgeIndex at hj; split at hj <;> omega
    have hj₁ : j<(R:ℤ) := by unfold edgeIndex at hj; split at hj <;> omega
    exact_mod_cast (hc.signedAdj hj₀ hj₁).1
  · simp only [Witness.weight,hj,↓reduceIte,Nat.cast_one,le_refl]

private theorem step_int_range (d : Digit) : -3*(R:ℤ) ≤ lower d ∧ upper d ≤ 3*(R:ℤ) := by
  rcases d with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem StepBounds.range {s : Digit → ℝ} (hs : StepBounds s) (d : Digit) : s d∈Icc (-3:ℝ) 3 := by
  have hR : 0 < (R:ℝ) := by positivity
  have h₀ : -3*(R:ℝ) ≤ (lower d:ℝ) := by exact_mod_cast (step_int_range d).1
  have h₁ : (upper d:ℝ) ≤ 3*(R:ℝ) := by
    have h : (upper d:ℝ) ≤ ((3*(R:ℤ):ℤ):ℝ) := Int.cast_le.mpr (step_int_range d).2
    norm_num [R] at h ⊢
    exact h
  constructor
  · apply (mul_le_mul_iff_left₀ hR).mp
    nlinarith only [h₀,(hs d).1]
  · apply (mul_le_mul_iff_left₀ hR).mp
    nlinarith only [h₁,(hs d).2]

private theorem actualTransfer_nonneg {r : Witness} {p s : Digit → ℝ}
    (hp : ProbabilityBounds r.env.p p) (x : ℝ) : 0 ≤ transfer p s r.env.profile x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun d _ => mul_nonneg (hp d).1 (r.env.profile_nonneg _)))

private theorem adjSum_real (r : Witness) (j : ℤ) : (r.adjSum j:ℝ) =
    ∑ d, (r.env.p.at d:ℝ) * (maxAt r.coeff (j-upper d) (upper d-lower d).toNat:ℝ) := by
  have h₁ : (0:Fin 2).succ = (1:Fin 3) := by decide
  have h₂ : (0:Fin 1).succ.succ = (2:Fin 3) := by decide
  simp only [Witness.adjSum,sum9,Nat.cast_add,Nat.cast_mul,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h₁,h₂]
  ring

/-- A checked J1 row implies the continuous adjoint test in (3). -/
theorem Checks.adjoint_le {r : Witness} (hc : Checks r) {p s : Digit → ℝ}
    (hp : ProbabilityBounds r.env.p p) (hs : StepBounds s)
    (hg : ∀ x∈Ioo (-1:ℝ) 1, 0<r.env.profile x) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) :
    (∑ d, p d * spatialCoeff r p s ((y-s d)/4)) ≤ (r.rho:ℝ)/unit * r.stepWeight y := by
  let j := ⌊(R:ℝ)*y⌋
  let U := (unit:ℝ)
  have hU : 0<U := by dsimp [U]; positivity
  have hR : 0<(R:ℝ) := by positivity
  have hj : -(R:ℤ) ≤ j ∧ j<(R:ℤ) := by
    constructor
    · apply Int.le_floor.mpr
      push_cast
      nlinarith only [mul_pos hR (sub_pos.mpr hy.1)]
    · apply Int.floor_lt.mpr
      change (R:ℝ)*y < ((R:ℤ):ℝ)
      rw [Int.cast_natCast]
      nlinarith only [mul_pos hR (sub_pos.mpr hy.2)]
  have hfin := hc.signedAdj hj.1 hj.2
  let M (d : Digit) := maxAt r.coeff (j-upper d) (upper d-lower d).toNat
  have hterms (d : Digit) : U^(r.exponent+1)*(p d*spatialCoeff r p s ((y-s d)/4)) ≤
      (r.env.p.at d:ℝ)*(M d:ℝ) := by
    let x := (y-s d)/4
    let e := ⌊4*(R:ℝ)*x⌋
    let Q := transfer p s r.env.profile x / r.env.profile x
    have hx : x∈Ioo (-1:ℝ) 1 := ⟨by dsimp only [x]; linarith [hy.1,(hs.range d).2],
      by dsimp only [x]; linarith [hy.2,(hs.range d).1]⟩
    have hr := hc.transfer_le hp hs hx
    change transfer p s r.env.profile x ≤ ((r.env.ratio e:ℝ)/unit)*r.env.profile x at hr
    have hQ : Q ≤ (r.env.ratio e:ℝ)/U := (div_le_iff₀ (hg x hx)).2 hr
    have hQ₀ : 0≤Q := div_nonneg (actualTransfer_nonneg hp x) (r.env.profile_nonneg x)
    have hQs : U*Q ≤ r.env.ratio e := by
      simpa only [mul_comm U] using (le_div_iff₀ hU).mp hQ
    have hP : U*p d ≤ r.env.p.at d := by
      simpa only [mul_comm U] using (le_div_iff₀ hU).mp (hp d).2
    have hxScale : 4*(R:ℝ)*x = (R:ℝ)*y-(R:ℝ)*s d := by dsimp only [x]; ring
    have hfloor₀ : (j:ℝ) ≤ (R:ℝ)*y := Int.floor_le _
    have hfloor₁ : (R:ℝ)*y < (j:ℝ)+1 := Int.lt_floor_add_one _
    have he₀ : j-upper d ≤ e := by
      apply Int.le_floor.mpr
      push_cast
      change (j:ℝ)-(upper d:ℝ) ≤ 4*(R:ℝ)*x
      rw [hxScale]
      linarith only [hfloor₀,(hs d).2]
    have he₁ : e ≤ j-lower d := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      push_cast
      change 4*(R:ℝ)*x < (j:ℝ)-(lower d:ℝ)+1
      rw [hxScale]
      linarith only [hfloor₁,(hs d).1]
    have heM : r.coeff e ≤ M d := by
      have h := interval_le_maxAt r.coeff he₀ he₁
      simpa only [M,show j-lower d-(j-upper d)=upper d-lower d by ring] using h
    have hw : r.stepWeight x = (r.weight (e/4):ℝ) := by
      have hScale : (R:ℝ)*x = (4*(R:ℝ)*x)/(4:ℕ) := by norm_num; ring
      dsimp only [Witness.stepWeight]
      rw [hScale,Int.floor_div_natCast]
      rfl
    have hC : r.stepWeight x*(U*Q)^r.exponent ≤ (M d:ℝ) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hU.le hQ₀) hQs _) (r.stepWeight_nonneg x)).trans ?_
      rw [hw]
      exact_mod_cast heM
    calc
      _ = (U*p d)*(r.stepWeight x*(U*Q)^r.exponent) := by
        dsimp only [x,Q,spatialCoeff]
        rw [pow_succ,mul_pow]
        ring
      _ ≤ _ := mul_le_mul hP hC (mul_nonneg (r.stepWeight_nonneg x) (pow_nonneg (mul_nonneg hU.le hQ₀) _)) (by positivity)
  have hSum : U^(r.exponent+1)*(∑ d, p d*spatialCoeff r p s ((y-s d)/4)) ≤ (r.adjSum j:ℝ) := by
    rw [Finset.mul_sum,adjSum_real]
    exact Finset.sum_le_sum fun d _ => hterms d
  have hbound : (r.adjSum j:ℝ) ≤ (r.rho:ℝ)*(U^r.exponent*r.stepWeight y) := by
    change (r.adjSum j:ℝ) ≤ (r.rho:ℝ)*((unit:ℝ)^r.exponent*(r.weight j:ℝ))
    exact_mod_cast hfin.2
  have huq : 0 < U^(r.exponent+1) := pow_pos hU _
  calc
    _ ≤ ((r.rho:ℝ)*(U^r.exponent*r.stepWeight y))/U^(r.exponent+1) := by
      apply (le_div_iff₀ huq).mpr
      simpa only [mul_comm (U^(r.exponent+1))] using hSum.trans hbound
    _ = _ := by
      change ((r.rho:ℝ)*(U^r.exponent*r.stepWeight y))/U^(r.exponent+1) = (r.rho:ℝ)/U*r.stepWeight y
      rw [pow_succ]
      field_simp

end Favard.LaggedCoarsePositive
