import Favard.KernelDigits
import Favard.DigitNorm

/-! The dyadic ratio-window estimate for the actual finite kernel average in
angle-density (4). -/
noncomputable section
open Finset Set
namespace Favard

private def digitMean (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  kernelScale k * ∑ w : DifferenceWord k, f (differencePrefix w)

private theorem digitMean_const (k : ℕ) (x : ℝ) : digitMean k (fun _ => x) = x := by
  have hc : (Fintype.card (DifferenceWord k) : ℝ) = 4^k := by norm_num [Fintype.card_fun]
  simp only [digitMean, sum_const, card_univ, nsmul_eq_mul, hc]
  rw [kernelScale, div_pow, one_pow]
  field_simp

private theorem digitMean_congr (k : ℕ) {f g : ℝ → ℝ}
    (h : ∀ w : DifferenceWord k, f (differencePrefix w) = g (differencePrefix w)) :
    digitMean k f = digitMean k g := by
  unfold digitMean
  congr 1
  exact sum_congr rfl fun w _ => h w

private theorem digitMean_mono (k : ℕ) {f g : ℝ → ℝ}
    (h : ∀ w : DifferenceWord k, f (differencePrefix w) ≤ g (differencePrefix w)) :
    digitMean k f ≤ digitMean k g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => h w) (kernelScale_pos k).le

private def signedLabel (d : Fin 3) : ℝ := 3*((d.val:ℝ)-1)

private theorem digitMean_step (k : ℕ) (f : ℝ → ℝ) :
    digitMean (k+1) f = ∑ d : Fin 3, diffDigitWeight d *
      digitMean k (fun y => f ((signedLabel d + y)/4)) := by
  have hs : (∑ w : DifferenceWord (k+1), f (differencePrefix w)) =
      ∑ d : DifferenceDigit, ∑ w : DifferenceWord k, f ((differenceDigit d+ differencePrefix w)/4) := by
    rw [← Fintype.sum_prod_type']
    exact ((Fin.consEquiv fun _ => DifferenceDigit).sum_comp (fun w => f (differencePrefix w))).symm.trans
      (sum_congr rfl fun p _ => congrArg f (differencePrefix_cons p.1 p.2))
  have hd (a b : Fin 2) : differenceDigit (a,b) = signedLabel (diffDigitOfPair a b) := by
    have he : (((diffDigitOfPair a b).val : ℝ)-1) = (a.val:ℝ) - (b.val:ℝ) := by
      exact_mod_cast diffDigitOfPair_signed a b
    simp [signedLabel, differenceDigit, he]
  rw [← diffDigit_regroup (fun d => digitMean k (fun y => f ((signedLabel d+y)/4)))]
  unfold digitMean
  rw [hs, Fintype.sum_prod_type, kernelScale_succ]
  simp_rw [hd, ← mul_sum]
  ring

private theorem center_append (j : ℕ) (w : DiffWord j) (d : Fin 3) :
    diffPrefixCenter (j+1) (w,d) = diffPrefixCenter j w + kernelScale j * signedLabel d / 4 := by
  simp only [diffPrefixCenter, diffPrefixCode, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one, pow_succ, kernelScale, signedLabel, one_div]
  ring

/-- Regroup the first j raw bit-pair digits by their signed values and
retain the exact independent binary tail law. -/
theorem differencePrefix_prefix_average (j k : ℕ) (f : ℝ → ℝ) :
    kernelScale (j+k) * (∑ w : DifferenceWord (j+k), f (differencePrefix w)) =
      ∑ w : DiffWord j, diffPrefixWeight j w *
        (kernelScale k * ∑ u : DifferenceWord k,
          f (diffPrefixCenter j w + kernelScale j * differencePrefix u)) := by
  change digitMean (j+k) f = ∑ w : DiffWord j, diffPrefixWeight j w *
    digitMean k (fun y => f (diffPrefixCenter j w + kernelScale j*y))
  induction j generalizing k with
  | zero =>
    change digitMean (0+k) f = ∑ _ : Unit, 1 * digitMean k (fun y => f (3*(4:ℝ)⁻¹^0*0+kernelScale 0*y))
    simp [kernelScale]
  | succ j ih =>
    rw [Nat.succ_add, ← Nat.add_succ, ih (k+1)]
    change _ = ∑ p : DiffWord j × Fin 3, (diffPrefixWeight j p.1 * diffDigitWeight p.2) * _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [digitMean_step, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_assoc]
    congr 2
    apply digitMean_congr
    intro u
    congr 1
    rw [center_append, kernelScale_succ]
    ring

private theorem digitMean_reflect (k : ℕ) (f : ℝ → ℝ) :
    digitMean k (fun y => f (-y)) = digitMean k f := by
  let e : DifferenceWord k ≃ DifferenceWord k :=
    Equiv.piCongrRight fun _ => Equiv.prodComm (Fin 2) (Fin 2)
  have hneg {m : ℕ} (w : DifferenceWord m) :
      differencePrefix (fun i => ((w i).2,(w i).1)) = -differencePrefix w := by
    induction m with
    | zero => simp [differencePrefix]
    | succ m ih =>
      simp only [differencePrefix, differenceDigit, Fin.tail_def] at *
      rw [ih (fun i => w i.succ)]
      ring
  unfold digitMean
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro w
  exact congrArg f (hneg w).symm

private theorem kernelAverage_digitMean (k : ℕ) (f : ℝ → ℝ → ℝ) :
    kernelAverage k f = digitMean k (fun u => digitMean k (fun v => f (3+u) (3+v))) := by
  have h (u : ℝ) : digitMean k (fun v => f (3+u) (3-v)) =
      digitMean k (fun v => f (3+u) (3+v)) := by
    simpa only [sub_eq_add_neg] using digitMean_reflect k (fun v => f (3+u) (3+v))
  rw [← funext h]
  simp only [kernelAverage, digitMean, kernelA, kernelB, ← mul_sum]
  ring

private theorem center_bound (j : ℕ) (w : DiffWord j) :
    |diffPrefixCenter j w| ≤ 1-kernelScale j := by
  induction j with
  | zero => norm_num [diffPrefixCenter,diffPrefixCode,kernelScale]
  | succ j ih =>
    rcases w with ⟨w,d⟩
    have hd : |signedLabel d| ≤ 3 := by fin_cases d <;> norm_num [signedLabel]
    rw [center_append, kernelScale_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos (kernelScale_pos j), abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [ih w, mul_le_mul_of_nonneg_left hd (kernelScale_pos j).le]

private theorem digitMean_prefix_upper (j k : ℕ) (f : ℝ → ℝ) (g : DiffWord j → ℝ)
    (h : ∀ w (u : DifferenceWord k), f (diffPrefixCenter j w + kernelScale j * differencePrefix u) ≤ g w) :
    digitMean (j+k) f ≤ ∑ w, diffPrefixWeight j w * g w := by
  unfold digitMean
  rw [differencePrefix_prefix_average]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (diffPrefixWeight_nonneg _ _)
  exact (digitMean_mono k (f := fun y => f (diffPrefixCenter j w + kernelScale j * y))
    (g := fun _ => g w) (h w)).trans_eq (digitMean_const k _)

/-- A bound uniform in the two tails gives a weighted estimate on the
coarse pair alone. -/
private theorem kernelAverage_prefix_upper (j k : ℕ) (f : ℝ → ℝ → ℝ)
    (g : DiffWord j → DiffWord j → ℝ)
    (h : ∀ w v (u y : DifferenceWord k), f
      (3+(diffPrefixCenter j w + kernelScale j * differencePrefix u))
      (3+(diffPrefixCenter j v + kernelScale j * differencePrefix y)) ≤ g w v) :
    kernelAverage (j+k) f ≤ ∑ w, ∑ v, diffPrefixWeight j w * diffPrefixWeight j v * g w v := by
  rw [kernelAverage_digitMean]
  simp_rw [mul_assoc, ← mul_sum]
  apply digitMean_prefix_upper
  intro w u
  exact digitMean_prefix_upper j k _ _ (fun v y => h w v u y)

private theorem center_tail_mem (j k : ℕ) (w : DiffWord j) (u : DifferenceWord k) :
    2 ≤ 3+(diffPrefixCenter j w + kernelScale j * differencePrefix u) ∧
    3+(diffPrefixCenter j w + kernelScale j * differencePrefix u) ≤ 4 := by
  have hc := abs_le.mp (center_bound j w)
  have hu := differencePrefix_bounds u
  have hk := kernelScale_pos k
  have h₁ := mul_le_mul_of_nonneg_left (show -1 ≤ differencePrefix u by linarith [hu.1])
    (kernelScale_pos j).le
  have h₂ := mul_le_mul_of_nonneg_left (show differencePrefix u ≤ 1 by linarith [hu.2])
    (kernelScale_pos j).le
  constructor <;> linarith [hc.1,hc.2]

private def ratioAnchor (x : ℝ) := max (1/3:ℝ) (min (2/3) x)

private theorem anchor_bounds (x : ℝ) : 1/3 ≤ ratioAnchor x ∧ ratioAnchor x ≤ 2/3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem slope_bounds (x : ℝ) : 1/2 ≤ ratioAnchor x/(1-ratioAnchor x) ∧
    ratioAnchor x/(1-ratioAnchor x) ≤ 2 := by
  have ha := anchor_bounds x
  have hd : 0 < 1-ratioAnchor x := by linarith [ha.2]
  exact ⟨(le_div_iff₀ hd).mpr (by linarith [ha.1]), (div_le_iff₀ hd).mpr (by linarith [ha.2])⟩

private theorem ratio_strip {A B x δ : ℝ} (hA : A ∈ Set.Icc 2 4) (hB : B ∈ Set.Icc 2 4)
    (hδ : 0 ≤ δ) (hr : A/(A+B) ∈ Set.Icc x (x+δ)) :
    0 ≤ A - (ratioAnchor x/(1-ratioAnchor x))*B ∧
    A - (ratioAnchor x/(1-ratioAnchor x))*B ≤ 24*δ := by
  let z := ratioAnchor x
  have hz := anchor_bounds x
  have hd : 0 < 1-z := by dsimp [z]; linarith [hz.2]
  have hAB : 0 < A+B := by linarith [hA.1,hB.1]
  have hr₁ : 1/3 ≤ A/(A+B) := (le_div_iff₀ hAB).mpr (by linarith [hA.1,hB.2])
  have hr₂ : A/(A+B) ≤ 2/3 := (div_le_iff₀ hAB).mpr (by linarith [hA.2,hB.1])
  have hzx : z = max (1/3) x := by
    unfold z ratioAnchor
    rw [min_eq_right (hr.1.trans hr₂)]
  have hlo : z*(A+B) ≤ A := (le_div_iff₀ hAB).mp (by rw [hzx]; exact max_le hr₁ hr.1)
  have hhi : A ≤ (z+δ)*(A+B) := (div_le_iff₀ hAB).mp (hr.2.trans
    (add_le_add_left (show x ≤ z by rw [hzx]; exact le_max_right _ _) _))
  have hid : A-z/(1-z)*B = (A-z*(A+B))/(1-z) := by field_simp; ring
  change 0 ≤ A-z/(1-z)*B ∧ A-z/(1-z)*B ≤ 24*δ
  rw [hid]
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  have hz' : z ≤ 2/3 := hz.2
  linarith only [hhi, mul_le_mul_of_nonneg_left (show A+B ≤ 8 by linarith [hA.2,hB.2]) hδ,
    mul_le_mul_of_nonneg_left hz' hδ]

/-- For any two finite raw difference words, the ratio window forces their
coarse centers into one affine strip of width 30 times the coarse scale. -/
private theorem prefix_ratio_strip (j k : ℕ) (x : ℝ) (w v : DiffWord j)
    (u y : DifferenceWord k) :
    let δ := kernelScale j
    let L := ratioAnchor x/(1-ratioAnchor x)
    let A := 3+(diffPrefixCenter j w + δ*differencePrefix u)
    let B := 3+(diffPrefixCenter j v + δ*differencePrefix y)
    A/(A+B) ∈ Set.Icc x (x+δ) →
    diffPrefixCenter j w - L*diffPrefixCenter j v ∈
      Set.Icc (3*L-3-3*δ) (3*L-3-3*δ+30*δ) := by
  dsimp only
  intro hr
  have h := ratio_strip (center_tail_mem j k w u) (center_tail_mem j k v y)
    (kernelScale_pos j).le hr
  let L := ratioAnchor x/(1-ratioAnchor x)
  have hL : 0 ≤ L := by have := (slope_bounds x).1; dsimp [L]; linarith
  have hL' : L ≤ 2 := (slope_bounds x).2
  have htail (a : DifferenceWord k) :
      -(kernelScale j) ≤ kernelScale j * differencePrefix a ∧
      kernelScale j * differencePrefix a ≤ kernelScale j := by
    have ha := differencePrefix_bounds a
    have hk := kernelScale_pos k
    have hd := (kernelScale_pos j).le
    constructor
    · simpa using mul_le_mul_of_nonneg_left (show -1 ≤ differencePrefix a by linarith [ha.1]) hd
    · simpa using mul_le_mul_of_nonneg_left (show differencePrefix a ≤ 1 by linarith [ha.2]) hd
  change _ - L*_ ∈ Set.Icc (3*L-3-3*kernelScale j) (3*L-3-3*kernelScale j+30*kernelScale j)
  change 0 ≤ _ - L*_ ∧ _ - L*_ ≤ 24*kernelScale j at h
  have hb₁ := mul_le_mul_of_nonneg_left (htail y).1 hL
  have hb₂ := mul_le_mul_of_nonneg_left (htail y).2 hL
  have hcost := mul_le_mul_of_nonneg_right hL' (kernelScale_pos j).le
  constructor <;> linarith only [h.1,h.2,(htail u).1,(htail u).2,hb₁,hb₂,hcost]

/-- The dyadic form of angle-density (4), for the original kernel ratio
A/(A+B) and every window location, including both endpoints. -/
theorem kernelAverage_ratio_window {j m : ℕ} (hjm : j ≤ m) (x : ℝ) :
    kernelAverage m (fun A B => if A/(A+B) ∈ Set.Icc x (x+kernelScale j) then 1 else 0) ≤
      21*(3/8:ℝ)^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hjm
  let L := ratioAnchor x/(1-ratioAnchor x)
  let c := 3*L-3-3*kernelScale j
  let R (w v : DiffWord j) := diffPrefixCenter j w - L*diffPrefixCenter j v ∈
    Set.Icc c (c+30*kernelScale j)
  have hL : 0 < L := by have := (slope_bounds x).1; dsimp [L]; linarith
  have h₁ := kernelAverage_prefix_upper j k
    (fun A B => if A/(A+B) ∈ Set.Icc x (x+kernelScale j) then (1:ℝ) else 0)
    (fun w v => if R w v then (1:ℝ) else 0) (by
      intro w v u y
      split_ifs with h h' h' <;> norm_num
      exact (h' (prefix_ratio_strip j k x w v u y h)).elim)
  have h₂ := diffPrefix_affine_strip_mass j hL (by norm_num : (0:ℝ) ≤ 30) c
  have hscale : (4:ℝ)⁻¹^j = kernelScale j := by simp [kernelScale,one_div]
  rw [hscale] at h₂
  have hcard : max (⌊(30/L)/3⌋₊+1) (⌊(30:ℝ)/3⌋₊+1) ≤ 21 := by
    have hd : (30/L)/3 ≤ 20 := by
      have h := (div_le_iff₀ hL).mpr (show (30:ℝ) ≤ 60*L by
        have hh : 1/2 ≤ L := (slope_bounds x).1
        linarith)
      linarith
    apply max_le
    · have hfl := Nat.floor_mono hd
      norm_num at hfl
      omega
    · norm_num
  have h' := mul_le_mul_of_nonneg_right (show
      ((max (⌊(30/L)/3⌋₊+1) (⌊(30:ℝ)/3⌋₊+1) : ℕ):ℝ) ≤ 21 by exact_mod_cast hcard)
      (show 0 ≤ (3/8:ℝ)^j by positivity)
  refine h₁.trans (le_trans (le_of_eq ?_) (h₂.trans h'))
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  by_cases h : R w v <;> simp [R] at h ⊢

/-- Correlation exponent of the three-valued difference digit law. -/
def differenceExponent : ℝ := Real.log (8/3) / Real.log 4

theorem differenceExponent_pos : 0 < differenceExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem kernelScale_rpow_exponent (j : ℕ) :
    kernelScale j ^ differenceExponent = (3/8:ℝ)^j := by
  have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<4)).ne'
  have h : (1/4:ℝ)^differenceExponent = 3/8 := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, differenceExponent,
      show -(Real.log 4) * (Real.log (8/3) / Real.log 4) = -(Real.log (8/3)) by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  unfold kernelScale
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num), h]

private theorem kernelAverage_mono {k : ℕ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ A B, f A B ≤ g A B) : kernelAverage k f ≤ kernelAverage k g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => sum_le_sum fun v _ => h (kernelA w) (kernelB v)) (sq_nonneg _)

/-- Full window estimate (4) for an arbitrary nonnegative width, including
a singleton. The absolute constant is 56. -/
theorem kernelAverage_ratio_interval (m : ℕ) (x s : ℝ) (hs : 0 ≤ s) :
    kernelAverage m (fun A B => if A/(A+B) ∈ Set.Icc x (x+s) then 1 else 0) ≤
      56*(s+kernelScale m)^differenceExponent := by
  have hd := differenceExponent_pos
  by_cases h₁ : s ≤ 1
  · let j := Nat.findGreatest (fun i => s ≤ kernelScale i) m
    have hj : j ≤ m := Nat.findGreatest_le _
    have hj' : s ≤ kernelScale j := Nat.findGreatest_spec (P := fun i => s ≤ kernelScale i) (m := 0) (Nat.zero_le m)
      (by simpa [kernelScale] using h₁)
    have hnext : kernelScale (j+1) ≤ s + kernelScale m := by
      by_cases he : j = m
      · rw [he, kernelScale_succ]
        linarith [kernelScale_pos m]
      · have hlt : j+1 ≤ m := by omega
        have hsmall : ¬s ≤ kernelScale (j+1) :=
          Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hlt
        linarith [kernelScale_pos m]
    have hpow := Real.rpow_le_rpow (kernelScale_pos (j+1)).le hnext hd.le
    rw [kernelScale_rpow_exponent, pow_succ] at hpow
    refine (kernelAverage_mono (g := fun A B => if A/(A+B) ∈ Set.Icc x (x+kernelScale j)
      then 1 else 0) ?_).trans ((kernelAverage_ratio_window hj x).trans ?_)
    · intro A B
      split_ifs with h h' h' <;> norm_num
      exact (h' ⟨h.1, by linarith [h.2]⟩).elim
    · linarith only [hpow]
  · have hmass : kernelAverage m (fun A B => if A/(A+B) ∈ Set.Icc x (x+s) then 1 else 0) ≤ 1 := by
      refine (kernelAverage_mono (g := fun _ _ => 1) ?_).trans_eq (kernelAverage_one m)
      intro A B
      split <;> norm_num
    have hpow := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ))
      (show 1 ≤ s+kernelScale m by linarith [kernelScale_pos m]) hd.le
    rw [Real.one_rpow] at hpow
    linarith only [hmass,hpow]

end Favard
