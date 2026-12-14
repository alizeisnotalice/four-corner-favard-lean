import Favard.Band

/-! Finite decomposition of the angular mean into copies of the basic band. -/

noncomputable section
open MeasureTheory Set
namespace Favard

private theorem fold_weight_cont : Continuous weight := by
  unfold weight
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    exact Or.inl (by positivity)

private theorem fold_direct_cont (l : ℕ) : Continuous (directWeight l) := by
  unfold directWeight
  exact fold_weight_cont.comp (continuous_const.mul continuous_id')

private theorem fold_pos {x : ℝ} (hx : x ∈ uIcc (1 / 2 : ℝ) 1) : 0 < x := by
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
  exact lt_of_lt_of_le (by norm_num) hx.1

/-- The reciprocal substitution reverses the endpoints of the half-band. -/
private theorem fold_reciprocal (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (1 / 2 : ℝ)..1, g (1 / (4 * x)) * (-1 / (4 * x ^ 2))) =
      ∫ s in (1 / 2 : ℝ)..1 / 4, g s := by
  have hd (x : ℝ) (hx : x ∈ uIcc (1 / 2 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => 1 / (4 * t)) (-1 / (4 * x ^ 2)) x := by
    have hx0 := fold_pos hx
    have h := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_mul 4)
      (show (4 : ℝ) * x ≠ 0 by positivity)
    rw [show (0 * (4 * x) - 1 * (4 * 1)) / (4 * x) ^ 2 = -1 / (4 * x ^ 2) by
      field_simp
      ring] at h
    exact h
  have hc : ContinuousOn (fun x : ℝ => -1 / (4 * x ^ 2)) (uIcc (1 / 2 : ℝ) 1) := by
    apply ContinuousOn.div (f := fun _ : ℝ => (-1 : ℝ)) (g := fun x : ℝ => 4 * x ^ 2)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx0 := fold_pos hx
      positivity
  have h := intervalIntegral.integral_comp_mul_deriv hd hc hg
  rw [show (1 : ℝ) / (4 * (1 / 2)) = 1 / 2 by norm_num, mul_one] at h
  exact h

private theorem fold_reflect (k l : ℕ) (hc : Continuous (slopeLength (k + 1)))
    (href : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 →
      slopeLength (k + 1) s = 2 * s * slopeLength k (1 / (4 * s))) :
    (∫ s in (1 / 4 : ℝ)..1 / 2, slopeLength (k + 1) s * directWeight l s) =
      band k (reflectedWeight l) := by
  have h := fold_reciprocal (fun s => slopeLength (k + 1) s * directWeight l s)
    (hc.mul (fold_direct_cont l))
  rw [intervalIntegral.integral_symm (1 / 2 : ℝ) (1 / 4), ← h, band,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 := fold_pos ht
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
  have hu : 1 / (4 * t) ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 4 * t)).mpr (by
    linarith [ht.1])
  have he : 1 / (4 * (1 / (4 * t))) = t := by field_simp
  dsimp only
  rw [href (by positivity) hu, he, reflectedWeight]
  field_simp
  ring

/-- The two halves are reduced to the same test interval, at consecutive depths. -/
private theorem fold_band (n l : ℕ) (hl : l < n) (hc : ∀ k, Continuous (slopeLength k))
    (href : ∀ (k : ℕ) {s : ℝ}, 0 < s → s ≤ 1 / 2 →
      slopeLength (k + 1) s = 2 * s * slopeLength k (1 / (4 * s))) :
    (∫ s in (1 / 4 : ℝ)..1, slopeLength (n - l) s * directWeight l s) = foldTerm n l := by
  have hg : Continuous (fun s => slopeLength (n - l) s * directWeight l s) :=
    (hc _).mul (fold_direct_cont l)
  have h := fold_reflect (n - l - 1) l (hc _) (href _)
  rw [show n - l - 1 + 1 = n - l by omega] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (1 / 4) (1 / 2)) (hg.intervalIntegrable (1 / 2) 1),
    h, add_comm]
  rfl

/-- On each geometric interval the length scale and the integration scale
combine to give a factor of 8 to the negative power l. -/
private theorem fold_scale (n l : ℕ) (hl : l < n)
    (hsep : ∀ (k m : ℕ) {s : ℝ}, 0 ≤ s → s ≤ (1 / 4) ^ m →
      slopeLength (k + m) s = (1 / 2) ^ m * slopeLength k (4 ^ m * s)) :
    (∫ s in (1 / 4 : ℝ) ^ (l + 1)..(1 / 4 : ℝ) ^ l, slopeLength n s * weight s) =
      (1 / 8 : ℝ) ^ l * ∫ t in (1 / 4 : ℝ)..1, slopeLength (n - l) t * directWeight l t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 1 / 4) (b := 1)
    (fun s => slopeLength n s * weight s) ((1 / 4 : ℝ) ^ l)
  rw [smul_eq_mul, mul_one, ← pow_succ] at h
  have hcoeff : (1 / 8 : ℝ) ^ l = (1 / 4 : ℝ) ^ l * (1 / 2 : ℝ) ^ l := by
    rw [← mul_pow]
    norm_num
  rw [← h, hcoeff, mul_assoc, ← intervalIntegral.integral_const_mul ((1 / 2 : ℝ) ^ l)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans ht.1
  have hs : (1 / 4 : ℝ) ^ l * t ≤ (1 / 4 : ℝ) ^ l :=
    mul_le_of_le_one_right (by positivity) ht.2
  have hslope := hsep (n - l) l (by positivity) hs
  have he : (4 : ℝ) ^ l * ((1 / 4 : ℝ) ^ l * t) = t := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [Nat.sub_add_cancel hl.le, he] at hslope
  dsimp only
  rw [hslope, mul_assoc, directWeight]

/-- The finite form of the band decomposition, with the unscaled tail retained. -/
theorem favardLength_eq_fold (n : ℕ)
    (hslope : favardLength n = 4 / Real.pi * ∫ t in (0 : ℝ)..1, slopeLength n t * weight t)
    (hc : ∀ k : ℕ, Continuous (slopeLength k))
    (href : ∀ (k : ℕ) {s : ℝ}, 0 < s → s ≤ 1 / 2 →
      slopeLength (k + 1) s = 2 * s * slopeLength k (1 / (4 * s)))
    (hsep : ∀ (k m : ℕ) {s : ℝ}, 0 ≤ s → s ≤ (1 / 4) ^ m →
      slopeLength (k + m) s = (1 / 2) ^ m * slopeLength k (4 ^ m * s)) :
    favardLength n =
      4 / Real.pi * (∑ l ∈ Finset.range n, (1 / 8 : ℝ) ^ l * foldTerm n l) + foldRemainder n := by
  let F (l : ℕ) := ∫ s in (0 : ℝ)..(1 / 4 : ℝ) ^ l, slopeLength n s * weight s
  have hg : Continuous (fun s => slopeLength n s * weight s) := (hc n).mul fold_weight_cont
  have hsum : (∑ l ∈ Finset.range n, (1 / 8 : ℝ) ^ l * foldTerm n l) = F 0 - F n := by
    rw [← Finset.sum_range_sub' F n]
    refine Finset.sum_congr rfl ?_
    intro l hl
    have hlt := Finset.mem_range.mp hl
    unfold F
    rw [intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), fold_scale n l hlt hsep,
      fold_band n l hlt hc href]
  rw [hslope, hsum, foldRemainder]
  unfold F
  rw [pow_zero]
  ring

end Favard
