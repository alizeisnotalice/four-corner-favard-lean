import Favard.LaggedTilt

/-! Exact upper enclosures for the three opposing delayed pair laws. -/
noncomputable section
namespace Favard.LaggedSpatial

def opposingBound (k : ℕ) (i j : Fin 3) : ℝ :=
  let equal := if k = 3 then 34448 else if k = 5 then 29956 else 27823
  let oneZero := if k = 3 then 120315 else if k = 5 then 115785 else 113133
  let opposite := if k = 3 then 156029 else if k = 5 then 178565 else 190267
  let center := if k = 3 then 137792 else if k = 5 then 119822 else 111291
  (if i = 1 ∧ j = 1 then center else if i = j then equal
    else if i = 1 ∨ j = 1 then oneZero else opposite) / 1000000

private theorem absPowEnclosure (c : ℝ) (k : ℕ) (hc : 0 ≤ c) {a b : ℝ}
    (ha : a^8 ≤ c^k) (hb : c^k ≤ b^8) (hb₀ : 0 ≤ b) :
    a ≤ c^((k:ℝ)/8) ∧ c^((k:ℝ)/8) ≤ b := by
  have he : (c^((k:ℝ)/8))^8 = c^k := by
    rw [← Real.rpow_mul_natCast hc, show (k:ℝ)/8 * (8:ℕ) = k by push_cast; ring, Real.rpow_natCast]
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Real.rpow_nonneg hc _) (by rwa [he]),
    le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hb₀ (by rwa [he])⟩

private theorem tilted_class_formula (h : ℝ) (i j : Fin 3) :
    let a := (2:ℝ)^(-h/192)
    let b := (2/3:ℝ)^(-h/192)
    let Z := a+2+b
    laggedTiltProb h i j =
      if i = 1 ∧ j = 1 then (2*b/3)/Z else if i = j then (b/6)/Z
      else if i = 1 ∨ j = 1 then (1/2)/Z else (a/2)/Z := by
  have hA : (1/2:ℝ)^(h/192) = (2:ℝ)^(-h/192) := by
    rw [neg_div, Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hB : (3/2:ℝ)^(h/192) = (2/3:ℝ)^(-h/192) := by
    rw [neg_div, Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hZ : laggedTiltZ h = ((2:ℝ)^(-h/192)+2+(2/3:ℝ)^(-h/192))/4 := by
    norm_num [laggedTiltZ, laggedTiltWeight, laggedFlatProb, laggedFlatWeight,
      laggedIndependentProb, laggedPi, Fin.sum_univ_three]
    simp only [hA,hB]
    ring
  have hn : ((2:ℝ)^(-h/192)+2+(2/3:ℝ)^(-h/192)) ≠ 0 := by positivity
  dsimp only
  rw [laggedTiltProb,hZ]
  fin_cases i <;> fin_cases j <;>
    norm_num [laggedTiltWeight, laggedFlatProb, laggedFlatWeight, laggedIndependentProb, laggedPi] <;>
    (try simp only [hA,hB]) <;> field_simp [hn] <;> ring

private theorem opposingBound_of_roots {k : ℕ} {al au bl bu : ℝ}
    (ha : al ≤ (2:ℝ)^((k:ℝ)/8) ∧ (2:ℝ)^((k:ℝ)/8) ≤ au)
    (hb : bl ≤ (2/3:ℝ)^((k:ℝ)/8) ∧ (2/3:ℝ)^((k:ℝ)/8) ≤ bu)
    (hz : 0 < al+2+bl) (i j : Fin 3)
    (hr : (if i = 1 ∧ j = 1 then 2*bu/3 else if i = j then bu/6
      else if i = 1 ∨ j = 1 then 1/2 else au/2) / (al+2+bl) ≤ opposingBound k i j) :
    laggedTiltProb (-24*(k:ℝ)) i j ≤ opposingBound k i j := by
  have h := tilted_class_formula (-24*(k:ℝ)) i j
  dsimp only at h
  rw [show -(-24*(k:ℝ))/192 = (k:ℝ)/8 by ring] at h
  rw [h]
  apply le_trans _ hr
  have hz' : al+2+bl ≤ (2:ℝ)^((k:ℝ)/8)+2+(2/3:ℝ)^((k:ℝ)/8) := by linarith [ha.1,hb.1]
  have hA₀ : 0 ≤ au := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _).trans ha.2
  have hB₀ : 0 ≤ bu := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) _).trans hb.2
  split_ifs <;> apply div_le_div₀ _ _ hz hz' <;> linarith [ha.2,hb.2]

theorem opposingBound_three (i j : Fin 3) : laggedTiltProb (-72) i j ≤ opposingBound 3 i j := by
  have ha := absPowEnclosure 2 3 (by norm_num)
    (a := 1296839554/1000000000) (b := 1296839555/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := absPowEnclosure (2/3) 3 (by norm_num)
    (a := 858945834/1000000000) (b := 858945835/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  convert opposingBound_of_roots ha hb (by norm_num) i j (by fin_cases i <;> fin_cases j <;> norm_num [opposingBound]) using 1 <;> norm_num

theorem opposingBound_five (i j : Fin 3) : laggedTiltProb (-120) i j ≤ opposingBound 5 i j := by
  have ha := absPowEnclosure 2 5 (by norm_num)
    (a := 1542210825/1000000000) (b := 1542210826/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := absPowEnclosure (2/3) 5 (by norm_num)
    (a := 776145176/1000000000) (b := 776145177/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  convert opposingBound_of_roots ha hb (by norm_num) i j (by fin_cases i <;> fin_cases j <;> norm_num [opposingBound]) using 1 <;> norm_num

theorem opposingBound_six (i j : Fin 3) : laggedTiltProb (-144) i j ≤ opposingBound 6 i j := by
  have ha := absPowEnclosure 2 6 (by norm_num)
    (a := 1681792830/1000000000) (b := 1681792831/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := absPowEnclosure (2/3) 6 (by norm_num)
    (a := 737787946/1000000000) (b := 737787947/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  convert opposingBound_of_roots ha hb (by norm_num) i j (by fin_cases i <;> fin_cases j <;> norm_num [opposingBound]) using 1 <;> norm_num

end Favard.LaggedSpatial
