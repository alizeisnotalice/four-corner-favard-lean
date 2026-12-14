import Favard.LaggedFlat
import Favard.LaggedFlatLogic
import Favard.LaggedFlatChecked
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set
namespace Favard.LaggedSpatial
open Favard.LaggedInverse

def eta : ℝ := 91/10000

theorem exp_quadratic_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 ∧ 1+x+x^2/2 ≤ Real.exp x := by
  constructor
  · let f (y : ℝ) := 1-y+y^2/2-Real.exp (-y)
    have hd (y : ℝ) : HasDerivAt f (-1+y+Real.exp (-y)) y := by
      dsimp [f]
      convert ((((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).sub
        (((hasDerivAt_id y).neg).exp)) using 1
      · funext z
        rfl
      · simp only [id, Pi.pow_apply, Pi.neg_apply]
        ring
    have hm := monotoneOn_of_deriv_nonneg (D := univ) convex_univ
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y _ => by rw [(hd y).deriv]; linarith [Real.add_one_le_exp (-y)])
    have hs := hm (mem_univ (0:ℝ)) (mem_univ x) hx
    have hf : f 0 = 0 := by norm_num [f]
    rw [hf] at hs
    dsimp [f] at hs
    linarith
  · let f (y : ℝ) := Real.exp y-(1+y+y^2/2)
    have hd (y : ℝ) : HasDerivAt f (Real.exp y-(1+y)) y := by
      dsimp [f]
      convert ((Real.hasDerivAt_exp y).sub
        (((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).add
          (((hasDerivAt_id y).pow 2).div_const 2))) using 1
      · funext z
        rfl
      · simp only [id, Pi.pow_apply, Pi.neg_apply]
        ring
    have hm := monotoneOn_of_deriv_nonneg (D := univ) convex_univ
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y _ => by rw [(hd y).deriv]; linarith [Real.add_one_le_exp y])
    have hs := hm (mem_univ (0:ℝ)) (mem_univ x) hx
    have hf : f 0 = 0 := by norm_num [f]
    rw [hf] at hs
    dsimp [f] at hs
    linarith

theorem flatProfile_nonneg (data : ℕ) (x : ℝ) : 0 ≤ flatProfile (flatKnots data) x := by
  let q := ⌊320*x⌋
  let t := 320*x-q
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le _), (Int.fract_lt_one _).le⟩
  unfold flatProfile
  rw [show 320*x = (q:ℝ)+t by dsimp [t]; ring, knotSpline_cell _ q ht]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by exact_mod_cast flatKnots_nonneg data q))
    (mul_nonneg ht.1 (by exact_mod_cast flatKnots_nonneg data (q+1)))

def flatLower := flatProfile (flatKnots flatMinusData)
def flatUpper (x : ℝ) : ℝ :=
  if |x| ≤ 1 then flatProfile (flatKnots flatPlusData) x else 0

private theorem flatNumerator_mono {u x : ℝ} {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) :
    flatNumerator u f x ≤ flatNumerator u g x := by
  unfold flatNumerator
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left (h _)
  unfold flatWeight
  split_ifs <;> norm_num

theorem flatLower_of_check
    (check : ∀ k : ℕ, k ≤ 1280 → flatCheck 200000000 1189129686 flatMinusData k = true)
    {u x : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840)) (hx : |x| ≤ 1) :
    Real.exp (-eta) * flatLower x ≤ flatTransfer u flatLower x := by
  have hg := flat_of_integerGap 200000000 1189129686 (flatKnots flatMinusData)
    (flatKnots_even flatMinusData) (flatCheck_sound check) hu hx
  have hm := mul_le_mul_of_nonneg_right (exp_quadratic_bounds (x := eta) (by norm_num [eta])).1
    (flatProfile_nonneg flatMinusData x)
  dsimp [flatTransfer, flatLower]
  norm_num [eta] at hm ⊢
  norm_num at hg
  linarith

theorem flatUpper_of_check
    (check : ∀ k : ℕ, k ≤ 1280 → flatCheck (-200000000) (-1210969686) flatPlusData k = true)
    {u x : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840)) (hx : |x| ≤ 1) :
    flatTransfer u flatUpper x ≤ Real.exp eta * flatUpper x := by
  have hg := flat_of_integerGap (-200000000) (-1210969686) (flatKnots flatPlusData)
    (flatKnots_even flatPlusData) (flatCheck_sound check) hu hx
  have hm := mul_le_mul_of_nonneg_right (exp_quadratic_bounds (x := eta) (by norm_num [eta])).2
    (flatProfile_nonneg flatPlusData x)
  have hn := flatNumerator_mono (u := u) (x := x) (f := flatUpper) (g := flatProfile (flatKnots flatPlusData)) (by
    intro y
    unfold flatUpper
    split
    · rfl
    · exact flatProfile_nonneg flatPlusData y)
  unfold flatTransfer
  simp only [flatUpper, hx, ↓reduceIte]
  norm_num [eta] at hm ⊢
  norm_num at hg
  linarith

theorem flatLower_bound {u x : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840))
    (hx : |x| ≤ 1) : Real.exp (-eta) * flatLower x ≤ flatTransfer u flatLower x :=
  flatLower_of_check flatLower_checked hu hx

theorem flatUpper_bound {u x : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840))
    (hx : |x| ≤ 1) : flatTransfer u flatUpper x ≤ Real.exp eta * flatUpper x :=
  flatUpper_of_check flatUpper_checked hu hx

theorem flatLower_support_comparison {x : ℝ} :
    0 ≤ flatLower x ∧ flatLower x ≤ (320 * (2:ℝ)^48) * tent x := by
  have hend : flatKnots flatMinusData 320 = 0 := by decide +kernel
  have hEq : flatLower = splineProfile 320 (fun k => (flatKnots flatMinusData k:ℝ)) := by
    funext x
    unfold flatLower flatProfile splineProfile
    congr 2
    funext k
    by_cases h : k.natAbs < 320
    · simp only [h, ↓reduceIte, flatKnots, Int.natAbs_natCast]
    · by_cases hk : k.natAbs = 320
      · simp only [flatKnots, hk] at hend ⊢
        exact_mod_cast hend
      · simp only [h, ↓reduceIte, flatKnots, show ¬k.natAbs ≤ 320 by omega, Int.cast_zero]
  rw [hEq]
  have hv (k : ℕ) (hk : k < 320) :
      (0:ℝ)*(1-(k:ℝ)/320) ≤ (flatKnots flatMinusData k:ℝ) ∧
      (flatKnots flatMinusData k:ℝ) ≤ 320*(2:ℝ)^48*(1-(k:ℝ)/320) := by
    constructor
    · rw [zero_mul]
      exact_mod_cast flatKnots_nonneg flatMinusData k
    · have h₀ : (k:ℝ) ≤ 319 := by exact_mod_cast (show k ≤ 319 by omega)
      have h₁ : (flatKnots flatMinusData (k:ℤ):ℝ) ≤ (2:ℝ)^48 := by
        unfold flatKnots
        split
        · exact_mod_cast (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^48)).le
        · norm_num
      nlinarith
  simpa only [zero_mul] using splineProfile_tent_bounds (n := 320) (by decide)
    (fun k => (flatKnots flatMinusData k:ℝ)) (c := 0) (C := 320*(2:ℝ)^48) hv x

theorem flatProfile_lower_from_nodes {data : ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ k ≤ m, (1:ℤ) ≤ flatKnots data (k:ℤ))
    {x : ℝ} (hx : 320*|x| ≤ m) : 1 ≤ flatProfile (flatKnots data) x := by
  have he : flatProfile (flatKnots data) |x| = flatProfile (flatKnots data) x := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, flatProfile_even _ (flatKnots_even data)]
  rw [← he]
  let y := 320*|x|
  have hy : 0 ≤ y := by dsimp [y]; positivity
  let q : ℤ := min ⌊y⌋ ((m:ℤ)-1)
  have hq₀ : 0 ≤ q := by
    apply le_min (Int.le_floor.mpr (by simpa using hy))
    omega
  have hq₁ : (q:ℝ) ≤ y :=
    (show (q:ℝ) ≤ (⌊y⌋:ℤ) by exact_mod_cast min_le_left ⌊y⌋ _).trans (Int.floor_le _)
  have hq₂ : y ≤ (q:ℝ)+1 := by
    dsimp [q]
    have hFloor : (⌊y⌋:ℝ) + 1 ≥ y := (Int.lt_floor_add_one y).le
    rw [Int.cast_min, ← min_add_add_right]
    push_cast
    apply le_min hFloor
    dsimp [y]
    linarith
  let t := y-(q:ℝ)
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr hq₁, by dsimp [t]; linarith⟩
  have hqm : q ≤ (m:ℤ)-1 := min_le_right ..
  have hqN : q.toNat ≤ m := by omega
  have hqpN : (q+1).toNat ≤ m := by omega
  have hlow₀ : (1:ℝ) ≤ (flatKnots data q:ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ flatKnots data q by
      simpa only [Int.toNat_of_nonneg hq₀] using h q.toNat hqN)
  have hlow₁ : (1:ℝ) ≤ (flatKnots data (q+1):ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ flatKnots data (q+1) by
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ q+1)] using h (q+1).toNat hqpN)
  change 1 ≤ knotSpline _ y
  rw [show y = (q:ℝ)+t by dsimp [t]; ring, knotSpline_cell _ q ht]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hlow₀),
    mul_nonneg ht.1 (sub_nonneg.mpr hlow₁)]

theorem flatLower_positive {x : ℝ} (hx : |x| ≤ 86/100) : 1 ≤ flatLower x := by
  apply flatProfile_lower_from_nodes (m := 276) (by decide)
  · have hl : checkRange (fun k => decide (1 ≤ flatKnots flatMinusData k)) 0 277 = true := by decide +kernel
    intro k hk
    exact of_decide_eq_true (checkRange_at hl (Nat.zero_le _) (by omega))
  · norm_num only [Nat.cast_ofNat]; linarith [hx]

theorem flatUpper_positive {x : ℝ} (hx : |x| ≤ 1) : 1 ≤ flatUpper x := by
  simp only [flatUpper, hx, ↓reduceIte]
  apply flatProfile_lower_from_nodes (m := 320) (by decide)
  · have hl : checkRange (fun k => decide (1 ≤ flatKnots flatPlusData k)) 0 321 = true := by decide +kernel
    intro k hk
    exact of_decide_eq_true (checkRange_at hl (Nat.zero_le _) (by omega))
  · norm_num only [Nat.cast_ofNat]; linarith [hx]

end Favard.LaggedSpatial
