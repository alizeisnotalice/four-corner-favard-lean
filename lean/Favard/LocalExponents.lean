import Favard.DensityIncrement

/-! The scalar loss at the end of the local energy argument, including the two rounded depths. -/

noncomputable section
namespace Favard

/-- The rate in the localized energy law. -/
def localScaleDecay (r : ℕ) : ℝ := (4:ℝ)^(-(r:ℝ)/160)

/-- The spectral tail exponent has sufficient slack to pay for the eighth-depth split. -/
theorem tailExponent_div_eight_gt : (1/160:ℝ) < tailExponent/8 := by
  have h := densityExponent_gt
  rw [densityExponent_eq_tail] at h
  have h' := (lt_div_iff₀ (by linarith [tailExponent_pos] : 0 < 2+tailExponent)).mp h
  linarith

/-- Bounds for the five terms before multiplying by their energy factors. The final factor
`4` absorbs the loss of strictly less than one digit when taking `r/8`. -/
theorem local_floor_losses {r : ℕ} (hr : 16 ≤ r) :
    let s := r/2
    let l := r/8
    (4:ℝ)^((s:ℝ)-r) ≤ localScaleDecay r ∧
    (4:ℝ)^(-densityExponent*(s:ℝ)) ≤ localScaleDecay r ∧
    (4:ℝ)^((l:ℝ)-r) ≤ localScaleDecay r ∧
    (4:ℝ)^(2*(l:ℝ)-s) ≤ localScaleDecay r ∧
    (4:ℝ)^(-tailExponent*(l:ℝ)) ≤ 4 * localScaleDecay r := by
  let s := r/2
  let l := r/8
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hr' : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hs₁ : 2*(s:ℝ) ≤ r := by exact_mod_cast (show 2*s ≤ r by dsimp [s]; omega)
  have hs₂ : (r:ℝ) ≤ 2*s+1 := by exact_mod_cast (show r ≤ 2*s+1 by dsimp [s]; omega)
  have hl₁ : 8*(l:ℝ) ≤ r := by exact_mod_cast (show 8*l ≤ r by dsimp [l]; omega)
  have hl₂ : (r:ℝ) ≤ 8*l+7 := by exact_mod_cast (show r ≤ 8*l+7 by dsimp [l]; omega)
  have ht : (1/20:ℝ) ≤ tailExponent := by linarith [tailExponent_div_eight_gt]
  have hpow {a : ℝ} (h : a ≤ -(r:ℝ)/160) : (4:ℝ)^a ≤ localScaleDecay r :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  refine ⟨hpow (by linarith only [hs₁, hr']), hpow ?_, hpow (by linarith only [hl₁, hr']),
    hpow (by linarith only [hs₂, hl₁, hr']), ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right densityExponent_gt.le hs₀, hs₂, hr']
  · have hh : -tailExponent*(l:ℝ) ≤ 1+(-(r:ℝ)/160) := by
      linarith only [mul_le_mul_of_nonneg_right ht hl₀, hl₂]
    simpa only [Real.rpow_add (by norm_num : (0:ℝ)<4), Real.rpow_one, localScaleDecay] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hh)

/-- The exact decay of the square-root spectral gain in terms of the real tail exponent. -/
theorem sqrt_gain_eq_tail_rpow (l : ℕ) :
    Real.sqrt ((27/32:ℝ)^l) = (4:ℝ)^(-tailExponent*(l:ℝ)) := by
  have h : (27/32:ℝ)^l = ((4:ℝ)^(-tailExponent*(l:ℝ)))^2 := by
    rw [gain_eq_four_rpow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
    congr 1; push_cast; ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- A single numerical prefactor suffices for all depths and all five contributions. -/
theorem local_exponent_budget {i r : ℕ} (hri : r ≤ i) (hr : 16 ≤ r) {C : ℝ} (hC : 0 ≤ C) :
    let s := r/2
    let l := r/8
    C * (((s:ℝ)+1)*(4:ℝ)^((s:ℝ)-r) + (4:ℝ)^(-densityExponent*(s:ℝ)) +
      ((i:ℝ)+1)*((4:ℝ)^((l:ℝ)-r) + (4:ℝ)^(2*(l:ℝ)-s) + (4:ℝ)^(-tailExponent*(l:ℝ)))) ≤
        (8*C)*((i:ℝ)+1)*localScaleDecay r := by
  dsimp only
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := local_floor_losses hr
  have hsr : r/2 ≤ i := by omega
  have hsi : ((r/2:ℕ):ℝ)+1 ≤ (i:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hsr 1
  have hpos : 0 ≤ localScaleDecay r := by unfold localScaleDecay; positivity
  have hbase : localScaleDecay r ≤ ((i:ℝ)+1)*localScaleDecay r :=
    le_mul_of_one_le_left hpos (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have ha := mul_le_mul hsi h₁ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) _) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₄) h₅)
    (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
  calc
    _ ≤ C * (8*(((i:ℝ)+1)*localScaleDecay r)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith only [ha,h₂,hbase,hb,
        show ((i:ℝ)+1) * (localScaleDecay r + localScaleDecay r + 4 * localScaleDecay r) =
          6*(((i:ℝ)+1)*localScaleDecay r) by ring]
    _ = _ := by ring

/-- The same budget in the native variables of the integral-density and spectral estimates. -/
theorem local_exponent_budget_geometric {i r : ℕ} (hri : r ≤ i) (hr : 16 ≤ r) {C : ℝ} (hC : 0 ≤ C) :
    let s := r/2
    let l := r/8
    C * (((s:ℝ)+1)*(4:ℝ)^((s:ℝ)-r) + densityRatio^s +
      ((i:ℝ)+1)*((4:ℝ)^((l:ℝ)-r) + (4:ℝ)^(2*(l:ℝ)-s) + Real.sqrt ((27/32:ℝ)^l))) ≤
        (8*C)*((i:ℝ)+1)*localScaleDecay r := by
  dsimp only; rw [sqrt_gain_eq_tail_rpow, densityRatio, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
  exact local_exponent_budget hri hr hC

end Favard
