import Favard.BalancedPositiveCertAdjoint
import Favard.Transfer

/-! Profile bounds and the actual balanced transition shifts. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Favard.BalancedPositiveCert

private def Digits.top : Digits → ℕ
  | .leaf n => n
  | .branch l r => max l.top r.top

private theorem Digits.get_le_top (t : Digits) (k : ℕ) : t.get k ≤ t.top := by
  induction t generalizing k with
  | leaf n => rfl
  | branch l r hl hr =>
    unfold Digits.get Digits.top
    split
    · exact (hl _).trans (le_max_left _ _)
    · exact (hr _).trans (le_max_right _ _)

theorem Envelope.profile_bdd (r : Envelope) : ∃ M : ℝ, ∀ x, r.profile x ≤ M := by
  refine ⟨(spacing:ℝ)*r.ord.top,fun x => ?_⟩
  by_cases hx : x∈Icc (-1:ℝ) 1
  · let z := (mesh:ℝ)*x
    let j := ⌊z⌋
    let t := z-(j:ℝ)
    have ht : t∈Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le z), by
      change z-(j:ℝ)≤1
      linarith only [Int.lt_floor_add_one z]⟩
    have h k : r.coarse k ≤ r.ord.top := by unfold Envelope.coarse; exact_mod_cast r.ord.get_le_top (k:ℤ).natAbs
    rw [Envelope.profile,indicator_of_mem hx]
    change (spacing:ℝ)*knotSpline r.coarse z ≤ _
    rw [show z=(j:ℝ)+t by dsimp only [t]; ring,knotSpline_cell _ _ ht]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (h j)),
      mul_nonneg ht.1 (sub_nonneg.mpr (h (j+1)))]
  · rw [r.profile_vanish hx]; positivity

/-- A positive lower bound on the archived ordinates gives one on the closed support. -/
theorem Envelope.profile_lower (r : Envelope) {c : ℕ} (hc : ∀ i ≤ mesh, c≤r.ord.get i)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : (spacing:ℝ)*c ≤ r.profile x := by
  let z := (mesh:ℝ)*x
  let j : ℤ := min ⌊z⌋ ((mesh:ℤ)-1)
  let t := z-(j:ℝ)
  have hz₀ : -(mesh:ℝ) ≤ z := by
    dsimp only [z]; linarith only [mul_le_mul_of_nonneg_left hx.1 (show 0≤(mesh:ℝ) by positivity)]
  have hz₁ : z ≤ (mesh:ℝ) := by
    dsimp only [z]; linarith only [mul_le_mul_of_nonneg_left hx.2 (show 0≤(mesh:ℝ) by positivity)]
  have hj₀ : -(mesh:ℤ) ≤ j := le_min (Int.le_floor.mpr (by push_cast; exact hz₀)) (by norm_num [mesh])
  have hj₁ : j+1 ≤ (mesh:ℤ) := by have := min_le_right ⌊z⌋ ((mesh:ℤ)-1); dsimp only [j]; omega
  have ht₀ : 0≤t := by
    have h : (j:ℝ) ≤ (⌊z⌋:ℤ) := by exact_mod_cast (min_le_left ⌊z⌋ ((mesh:ℤ)-1))
    exact sub_nonneg.mpr (h.trans (Int.floor_le _))
  have ht₁ : t≤1 := by
    change z-(min ⌊z⌋ ((mesh:ℤ)-1):ℤ) ≤ (1:ℝ)
    rcases min_choice ⌊z⌋ ((mesh:ℤ)-1) with hh|hh
    · rw [hh]; linarith only [Int.lt_floor_add_one z]
    · rw [hh]; push_cast; norm_num [mesh] at hz₁ ⊢; linarith only [hz₁]
  rw [Envelope.profile,indicator_of_mem hx]
  change (spacing:ℝ)*c ≤ (spacing:ℝ)*knotSpline r.coarse z
  rw [show z=(j:ℝ)+t by dsimp only [t]; ring,knotSpline_cell _ _ ⟨ht₀,ht₁⟩]
  have hc₀ : (c:ℝ) ≤ r.coarse j := by unfold Envelope.coarse; exact_mod_cast hc j.natAbs (by omega)
  have hc₁ : (c:ℝ) ≤ r.coarse (j+1) := by unfold Envelope.coarse; exact_mod_cast hc (j+1).natAbs (by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hc₀),
    mul_nonneg ht₀ (sub_nonneg.mpr hc₁)]

def balancedShift (u : ℝ) (d : Digit) : ℝ :=
  transferStep d.1*u+transferStep d.2*(3-u)

/-- The signed endpoints enclose the actual balanced-coordinate shifts. -/
theorem balancedShift_stepBounds {u : ℝ} (hu : (R:ℝ)*u ∈ Icc 5759 5760) : StepBounds (balancedShift u) := by
  intro d
  let t := ((R:ℝ)*u-5759)/1
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hu.1) (by norm_num)
  have ht₁ : t≤1 := (div_le_one (by norm_num)).2 (by linarith [hu.2])
  have he : (R:ℝ)*balancedShift u d = (1-t)*(shiftAt 5759 d:ℝ)+t*(shiftAt 5760 d:ℝ) := by
    unfold balancedShift transferStep shiftAt
    push_cast
    dsimp only [t]
    norm_num [R]
    ring
  rw [he]
  constructor
  · have h₀ : (lower d:ℝ) ≤ (shiftAt 5759 d:ℝ) := by exact_mod_cast (min_le_left .. : lower d ≤ _)
    have h₁ : (lower d:ℝ) ≤ (shiftAt 5760 d:ℝ) := by exact_mod_cast (min_le_right .. : lower d ≤ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀),mul_nonneg ht₀ (sub_nonneg.mpr h₁)]
  · have h₀ : (shiftAt 5759 d:ℝ) ≤ (upper d:ℝ) := by exact_mod_cast (le_max_left .. : _ ≤ upper d)
    have h₁ : (shiftAt 5760 d:ℝ) ≤ (upper d:ℝ) := by exact_mod_cast (le_max_right .. : _ ≤ upper d)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀),mul_nonneg ht₀ (sub_nonneg.mpr h₁)]

theorem Checks.balanced_adjoint_le {r : Witness} (h : Checks r) {p : Digit → ℝ} {u : ℝ}
    (hp : ProbabilityBounds r.env.p p) (hu : (R:ℝ)*u∈Icc 5759 5760)
    {c : ℕ} (hc : 0<c) (hord : ∀ i≤mesh, c≤r.env.ord.get i) :
    ∀ᵐ y ∂volume.restrict (Ioo (-1:ℝ) 1),
      (∑ d, p d * spatialCoeff r p (balancedShift u) ((y-balancedShift u d)/4)) ≤
        (r.rho:ℝ)/unit * r.stepWeight y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  refine h.adjoint_le hp (balancedShift_stepBounds hu) (fun x hx => ?_) hy
  exact (mul_pos (by positivity) (by exact_mod_cast hc : 0<(c:ℝ))).trans_le
    (r.env.profile_lower hord (Ioo_subset_Icc_self hx))

end Favard.BalancedPositiveCert
