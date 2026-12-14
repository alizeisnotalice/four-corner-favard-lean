import Favard.SpectralScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact balance of the freezing and high-frequency losses. The floor is
taken at a real depth, so both terms are estimated without changing β. -/
noncomputable section
namespace Favard

def tailExponent : ℝ := (3*differenceExponent-2)/2
def tailDepth (k : ℕ) : ℕ := ⌊(k:ℝ)/(2+tailExponent)⌋₊

theorem tailExponent_pos : 0 < tailExponent := by
  have h := densityExponent_gt
  have hd := differenceExponent_pos
  unfold densityExponent at h
  have hh := (lt_div_iff₀ (by linarith : 0 < 3*differenceExponent+2)).mp h
  unfold tailExponent
  linarith

theorem densityExponent_eq_tail : densityExponent = tailExponent/(2+tailExponent) := by
  unfold densityExponent tailExponent
  have hd := differenceExponent_pos
  apply (div_eq_div_iff (by linarith) (by linarith)).mpr
  ring

theorem gain_eq_four_rpow : (27/32:ℝ) = (4:ℝ)^(-2*tailExponent) := by
  have he : (4:ℝ)^(-differenceExponent) = 3/8 := by simpa using pow_four_neg_exponent 1
  have hx : -2*tailExponent = 2 + (-differenceExponent)*3 := by unfold tailExponent; ring
  rw [hx, Real.rpow_add (by norm_num : (0:ℝ)<4), Real.rpow_mul (by norm_num : (0:ℝ)≤4), he]
  norm_num

theorem tailDepth_double_le (k : ℕ) : 2*tailDepth k ≤ k := by
  have ha := tailExponent_pos
  have hk := Nat.floor_le (div_nonneg (Nat.cast_nonneg (α:=ℝ) k) (by linarith : 0 ≤ 2+tailExponent))
  have h := (le_div_iff₀ (by linarith : 0 < 2+tailExponent)).mp hk
  change (tailDepth k : ℝ)*(2+tailExponent) ≤ k at h
  exact_mod_cast (show 2*(tailDepth k:ℝ) ≤ k by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (tailDepth k)) ha.le])

theorem density_losses (k : ℕ) :
    (4:ℝ)^(-(k-tailDepth k : ℕ) : ℝ) * (4:ℝ)^(tailDepth k) ≤
      (4:ℝ)^(-densityExponent*(k:ℝ)) ∧
    Real.sqrt ((27/32:ℝ)^(tailDepth k)) ≤
      (4:ℝ)^tailExponent * (4:ℝ)^(-densityExponent*(k:ℝ)) := by
  let l := tailDepth k
  have ha := tailExponent_pos
  have hb : 0 < 2+tailExponent := by linarith
  have ht : l ≤ k := by have h := tailDepth_double_le k; dsimp [l]; omega
  have hle : (l:ℝ) ≤ (k:ℝ)/(2+tailExponent) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hb.le)
  have hlt : (k:ℝ)/(2+tailExponent) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hβ : densityExponent*(k:ℝ) = tailExponent*((k:ℝ)/(2+tailExponent)) := by
    rw [densityExponent_eq_tail]; ring
  have hid : 2*((k:ℝ)/(2+tailExponent)) - k = -(densityExponent*(k:ℝ)) := by
    rw [hβ]; field_simp; ring
  constructor
  · change (4:ℝ)^(-((k-l:ℕ):ℝ)) * (4:ℝ)^l ≤ _
    rw [Nat.cast_sub ht, ← Real.rpow_natCast 4 l, ← Real.rpow_add (by norm_num : (0:ℝ)<4)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hle,hid])
  · change Real.sqrt ((27/32:ℝ)^l) ≤ _
    have hpow : (27/32:ℝ)^l = ((4:ℝ)^(-tailExponent*(l:ℝ)))^2 := by
      rw [gain_eq_four_rpow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
      congr 1
      push_cast
      ring
    rw [hpow, Real.sqrt_sq (by positivity), ← Real.rpow_add (by norm_num : (0:ℝ)<4)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hβ, mul_lt_mul_of_pos_left hlt ha]

end Favard
