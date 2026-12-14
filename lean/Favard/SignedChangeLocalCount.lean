import Favard.SignedChangeAngular

/-! Fixed-slope count of starts in a short window near the left endpoint,
including coincidences and all closed interval boundaries. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

private theorem Z_left_of_zero (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : x < 0) :
    Z k t x = 0 :=
  le_antisymm (le_of_not_gt fun h => hx.not_ge (Z_pos_subset k ht h).1) (Z_nonneg _ _ _)

private theorem Z_right_of_one (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 1 < x) :
    Z k t x = 0 :=
  le_antisymm (le_of_not_gt fun h => hx.not_ge (Z_pos_subset k ht h).2) (Z_nonneg _ _ _)

/-- No point has more than two real children, including exceptional walls. -/
theorem Z_le_two_pow (k : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    Z k t x ≤ 2^k := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  induction k generalizing x with
  | zero => simpa only [pow_zero] using Z_le_pow 0 t x
  | succ k ih =>
    rw [Z_succ,pow_succ]
    by_cases h : x ≤ 1/4
    · rw [Z_left_of_zero k ht (by linarith : 4*x-(3-normShift t)<0),
        Z_left_of_zero k ht (by linarith : 4*x-3<0)]
      linarith only [ih (4*x),ih (4*x-normShift t)]
    rw [Z_right_of_one k ht (by linarith : 1<4*x)]
    by_cases h' : x < 3/4
    · rw [Z_left_of_zero k ht (by linarith : 4*x-3<0)]
      linarith only [ih (4*x-normShift t),ih (4*x-(3-normShift t))]
    · rw [Z_right_of_one k ht (by linarith : 1<4*x-normShift t)]
      linarith only [ih (4*x-(3-normShift t)),ih (4*x-3)]

theorem Z_left_quarter (k : ℕ) {t x : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (hx : x < 1/4) :
    Z (k+1) t x = Z k t (4*x) := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < 1+t := by linarith
  have h₁ : 1 ≤ normShift t := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : normShift t ≤ 3/2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [Z_succ,Z_left_of_zero k ht (by linarith : 4*x-normShift t<0),
    Z_left_of_zero k ht (by linarith : 4*x-(3-normShift t)<0),Z_left_of_zero k ht (by linarith : 4*x-3<0)]
  ring

theorem Z_sq_endpoint_bound (k : ℕ) {t x : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (hx : 0 ≤ x) :
    (Z k t x)^2 ≤ 1+4*(4:ℝ)^k*x := by
  induction k generalizing x with
  | zero =>
    have h := Z_le_two_pow 0 hl hu x
    norm_num at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Z_nonneg 0 t x)]
  | succ k ih =>
    by_cases hh : x < 1/4
    · rw [Z_left_quarter _ hl hu hh,pow_succ (4:ℝ) k]
      linarith only [ih (x := 4*x) (by linarith)]
    · have ha := pow_le_pow_left₀ (Z_nonneg _ _ _) (Z_le_two_pow (k+1) hl hu x) 2
      rw [← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2=4 by norm_num] at ha
      nlinarith [mul_nonneg (show 0 ≤ (4:ℝ)^(k+1) by positivity) (show 0≤x-1/4 by linarith)]

/-- Indices are labels, so if several projected starts coincide they are all
retained. -/
def startsInWindow (k : ℕ) (t q w : ℝ) : Finset ℕ :=
  (Finset.range (4^k)).filter fun i => prefixStart k i t ∈ Icc q (q+w)

theorem startsInWindow_bound (k : ℕ) {t q w : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (hw : 0 ≤ w) :
    ((startsInWindow k t q w).card : ℝ) / (4:ℝ)^k ≤
      (w+1/(4:ℝ)^k) * Real.sqrt (1+4*(4:ℝ)^k*(q+w+1/(4:ℝ)^k)) := by
  let s := 1/(4:ℝ)^k
  let W := startsInWindow k t q w
  let S := Icc q (q+w+s)
  let F (i : ℕ) := tile (4^k) i (prefixCoeff k i) t
  let M := Real.sqrt (1+4*(4:ℝ)^k*(q+w+s))
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by linarith
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have htile (i : ℕ) : Integrable (F i) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hmass (i : ℕ) (hi : i ∈ W) : (∫ x in S, F i x) = s := by
    obtain ⟨hidx,hmem⟩ := Finset.mem_filter.mp hi
    have he := prefixStart_eq_tileStart k i (Finset.mem_range.mp hidx) ht
    have Hs : (1:ℝ)/((4^k : ℕ) : ℝ) = s := by simp [s]
    let a := tileStart (4^k) i (prefixCoeff k i) t
    have hmem' : a ∈ Icc q (q+w) := by
      change tileStart (4^k) i (prefixCoeff k i) t ∈ _
      rw [← he]
      exact hmem
    have hsub : Icc a (a+s) ⊆ S := by
      rintro x ⟨h₁,h₂⟩
      exact ⟨hmem'.1.trans h₁,by linarith only [h₂,hmem'.2]⟩
    change (∫ x in S, (Icc a (a+1/((4^k:ℕ):ℝ))).indicator (fun _ => (1:ℝ)) x) = s
    rw [Hs,integral_indicator_const _ measurableSet_Icc,Measure.real,
      Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hsub]
    change (volume.real (Icc a (a+s))) • (1:ℝ) = s
    rw [Real.volume_real_Icc_of_le (by linarith)]
    simp
  have hb (x : ℝ) (hx : x ∈ S) : Z k t x ≤ M := by
    by_cases h : 0 ≤ x
    · apply Real.le_sqrt_of_sq_le
      exact (Z_sq_endpoint_bound k hl hu h).trans (by
        have H := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 4*(4:ℝ)^k by positivity)
        linarith only [H])
    · rw [Z_left_of_zero k ht (lt_of_not_ge h)]
      exact hM
  have hZsum := (hasTiles_prefixCoeff k).2.2 t hl hu
  have hsum : ∀ x, (∑ i ∈ W, F i x) ≤ Z k t x := by
    intro x
    rw [hZsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => indicator_nonneg (fun _ _ => zero_le_one) x)
  change (W.card:ℝ)/(4:ℝ)^k ≤ (w+s)*M
  calc
    _ = ∑ i ∈ W, ∫ x in S, F i x := by
      rw [Finset.sum_congr rfl (fun i hi => hmass i hi), Finset.sum_const, nsmul_eq_mul,div_eq_mul_inv]
      simp [s]
    _ = ∫ x in S, ∑ i ∈ W, F i x := (integral_finsetSum W (fun i _ => (htile i).integrableOn)).symm
    _ ≤ ∫ _x in S, M := by
      apply setIntegral_mono_on (integrable_finsetSum W (fun i _ => (htile i).integrableOn))
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      exact fun x hx => (hsum x).trans (hb x hx)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (show q ≤ q+w+s by linarith),smul_eq_mul]
      ring

/-- At a fixed boundary slope, a window of width at most C word widths
situated in the O(b) endpoint region contains O_C(sqrt(b/width)) labels. -/
theorem startsInWindow_endpoint_bound (k : ℕ) {t q w C b : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hb : 0 < b) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hs : 1/(4:ℝ)^k ≤ 32*b) (hwidth : w ≤ C/(4:ℝ)^k)
    (hregion : q+w+1/(4:ℝ)^k ≤ C*b) :
    ((startsInWindow k t q w).card : ℝ) ≤
      (C+1)*Real.sqrt (32+4*C)*Real.sqrt (b*(4:ℝ)^k) := by
  have hM : 0 < (4:ℝ)^k := by positivity
  have hh := startsInWindow_bound k hl hu hw (q := q)
  have hab := (div_le_iff₀ hM).mp hs
  have harg : 1+4*(4:ℝ)^k*(q+w+1/(4:ℝ)^k) ≤ (32+4*C)*(b*(4:ℝ)^k) := by
    have hmain := mul_le_mul_of_nonneg_left hregion (show 0 ≤ 4*(4:ℝ)^k by positivity)
    linarith only [hab,hmain]
  have hroot := Real.sqrt_le_sqrt harg
  rw [Real.sqrt_mul (by positivity : 0≤32+4*C)] at hroot
  have hsum : w+1/(4:ℝ)^k ≤ (C+1)/(4:ℝ)^k := by rw [add_div]; linarith only [hwidth]
  have h := hh.trans (mul_le_mul hsum hroot (Real.sqrt_nonneg _) (div_nonneg (by linarith) hM.le))
  have H := (div_le_iff₀ hM).mp h
  calc
    _ ≤ _ := H
    _ = _ := by field_simp

/-- Entire-shell candidate set. A label is retained if its actual pointwise
change pulse can meet the endpoint region at some angle of the shell. -/
noncomputable def shellChangeLabels (k : ℕ) (b : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (4^k)).filter (fun i => ∃ p ∈ Icc b (2*b), ∃ y ∈ Icc 0 (4*p),
    signedChange 0 (signedSlope p) ((4:ℝ)^k*(y-prefixStart k i (signedSlope p))) ≠ 0)

theorem shellChangeLabels_geometry (k : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    {i : ℕ} (hi : i ∈ shellChangeLabels k b) :
    1/(4:ℝ)^k ≤ 32*b ∧ (i:ℝ) ≤ 10*b*(4:ℝ)^k := by
  classical
  obtain ⟨hi',p,hp,y,hy,hn⟩ := Finset.mem_filter.mp hi
  have hM : 0 < (4:ℝ)^k := by positivity
  have hp₀ := hb.le.trans hp.1
  have H := signedSlope_spec hp₀ (show p ≤ 1/4 by linarith [hp.2])
  have hpos : 0 ≤ signedSlope p := by linarith [H.1]
  have hZ : 1/4 ≤ (4:ℝ)^k*(y-prefixStart k i (signedSlope p)) := by
    by_contra! h
    exact hn (signedChange_zero_left 0 H.1 H.2.1 (by simpa using h))
  have he := prefixStart_eq_tileStart k i (Finset.mem_range.mp hi') hpos
  have hn₀ := (hasTiles_prefixCoeff k).2.1 i (Finset.mem_range.mp hi') _ H.1 H.2.1
  have hst : 0 ≤ prefixStart k i (signedSlope p) := he.symm ▸ hn₀
  have hwidth : 1/((4:ℝ)^k) ≤ 4*(y-prefixStart k i (signedSlope p)) := by
    apply (div_le_iff₀ hM).mpr
    linarith only [hZ]
  have hst' : prefixStart k i (signedSlope p) ≤ y := by
    apply sub_nonneg.mp
    exact (mul_nonneg_iff_of_pos_left hM).mp (by linarith only [hZ])
  have hE := (abs_le.mp ((hasTiles_prefixCoeff k).1 i (Finset.mem_range.mp hi'))).1
  have hc : -p ≤ prefixCoeff k i*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hE) hp₀]
  rw [he,tileStart,H.2.2] at hst'
  push_cast at hst'
  constructor
  · linarith [hy.2,hp.2]
  · apply (div_le_iff₀ hM).mp
    linarith [hy.2,hp.2]

theorem shellChangeLabels_card (k : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    ((shellChangeLabels k b).card : ℝ) / (4:ℝ)^k ≤ 42*b := by
  classical
  by_cases h : (shellChangeLabels k b).Nonempty
  · obtain ⟨j,hj⟩ := h
    have hc := (shellChangeLabels_geometry k hb hb' hj).1
    let cut := 10*b*(4:ℝ)^k
    have cut_pos : 0 ≤ cut := by dsimp [cut]; positivity
    have hs : shellChangeLabels k b ⊆ Finset.range (⌊cut⌋₊+1) := by
      intro i hi
      exact Finset.mem_range.mpr ((Nat.le_floor_iff cut_pos).mpr
        (shellChangeLabels_geometry k hb hb' hi).2 |> Nat.lt_succ_of_le)
    have hl := Finset.card_le_card hs
    rw [Finset.card_range] at hl
    have hl' : ((shellChangeLabels k b).card : ℝ) ≤ (⌊cut⌋₊:ℝ)+1 := by exact_mod_cast hl
    have hM : 0 < (4:ℝ)^k := by positivity
    have hm := (div_le_iff₀ hM).mp hc
    apply (div_le_iff₀ hM).mpr
    have H := Nat.floor_le cut_pos
    dsimp [cut] at H
    linarith only [hl',H,hm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity

end Favard
