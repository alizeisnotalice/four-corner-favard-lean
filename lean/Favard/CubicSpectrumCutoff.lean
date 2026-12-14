import Favard.CubicSpectrumBand

/-! Uniform cubic energy through the finite-depth supercritical cutoff. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard


private theorem rect_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (a b c d : ℝ) : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d) := by
  refine (hF.continuousOn.integrableOn_compact ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set ?_
  exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

private theorem int_inside {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  have h := rect_integrable hF a b c d
  rw [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [intervalIntegral.integral_of_le hcd, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact h.integral_prod_left


private theorem continuous_section {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (z : ℝ) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)


def cubicShellRatio : ℝ := (4:ℝ)^(1/16:ℝ)*4*(3/16:ℝ)^(15/16:ℝ)

private theorem cubicShellRatio_pos : 0 < cubicShellRatio := by unfold cubicShellRatio; positivity

theorem cubicShellRatio_lt_one : cubicShellRatio < 1 := by
  have h : cubicShellRatio^16 < 1 := by
    unfold cubicShellRatio
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  by_contra! hn
  linarith only [h,one_le_pow₀ hn (n := 16)]

private def cutoffIndex (b : ℕ) : ℕ := b+b/32+4

private theorem cutoff_le (b : ℕ) : cubicCutoff b ≤ (4:ℝ)^(cutoffIndex b) := by
  have he : b ≤ 32*(b/32+1) := by omega
  have he' : (b:ℝ) ≤ 32*((b/32:ℕ)+1:ℝ) := by exact_mod_cast he
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (show (33/32:ℝ)*b ≤ ((b+b/32+1:ℕ):ℝ) by push_cast; linarith)
  rw [Real.rpow_natCast] at hh
  unfold cubicCutoff cutoffIndex
  have ht : 8*(4:ℝ)^(b+b/32+1) ≤ (4:ℝ)^(b+b/32+4) := by
    rw [show b+b/32+4 = (b+b/32+1)+3 by omega,pow_add _ _ 3]
    nlinarith only [show (0:ℝ) ≤ 4^(b+b/32+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ht

private theorem cubicShell_le (b q : ℕ) (hq : q < cutoffIndex b) :
    ((4:ℝ)^q)^(1/16:ℝ)*4^q*(3/16:ℝ)^(min q b) ≤ (16/3:ℝ)^4*cubicShellRatio^q := by
  have hq' : 15*q ≤ 16*(min q b+4) := by unfold cutoffIndex at hq; omega
  have hq'' : (15:ℝ)*q ≤ 16*((min q b:ℕ)+4:ℝ) := by exact_mod_cast hq'
  have hdec := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (3/16:ℝ)) (by norm_num)
    (show (15/16:ℝ)*q ≤ (min q b+4:ℕ) by rw [Nat.cast_add,Nat.cast_ofNat]; linarith)
  rw [Real.rpow_natCast,pow_add,Real.rpow_mul_natCast (by norm_num)] at hdec
  have hdec' : (3/16:ℝ)^(min q b) ≤ (16/3:ℝ)^4*((3/16:ℝ)^(15/16:ℝ))^q := by
    linarith only [hdec]
  have he : ((4:ℝ)^q)^(1/16:ℝ) = ((4:ℝ)^(1/16:ℝ))^q := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  rw [he]
  refine (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq ?_
  unfold cubicShellRatio
  rw [mul_pow,mul_pow]
  ring

def cubicSpectrumConstant : ℝ := 2*(2+960*(16/3:ℝ)^4*(1-cubicShellRatio)⁻¹)

theorem cubicSpectrumConstant_pos : 0 < cubicSpectrumConstant := by
  have hx : 0 < 1-cubicShellRatio := sub_pos.mpr cubicShellRatio_lt_one
  unfold cubicSpectrumConstant
  positivity

private theorem cubic_low_bound (b : ℕ) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in (0:ℝ)..1, cubicIntegrand b z s) ≤ 2 := by
  have hpt (z s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : cubicIntegrand b z s ≤ 2 := by
    have hw : cubicWeight s ≤ 2 := by
      unfold cubicWeight
      rw [abs_of_nonneg hs.1]
      exact (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2] : 1+s ≤ 2) (by norm_num)).trans
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (pow_le_one₀
      (cubicProjection_nonneg _ _ _) (cubicProjection_le_one _ _ _))).trans hw
  have hc := cubicIntegrand_continuous b
  have h := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 3/4)
    (int_inside hc (by norm_num) (by norm_num : (0:ℝ) ≤ 1))
    ((continuous_const (y := (2:ℝ))).intervalIntegrable _ _) (fun z _ => by
      have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        ((continuous_section hc z).intervalIntegrable (μ := volume) _ _)
        ((continuous_const (y := (2:ℝ))).intervalIntegrable _ _) (hpt z)
      simpa using h)
  exact h.trans (by norm_num)

private theorem cubic_positive_bound (b : ℕ) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in (0:ℝ)..(4:ℝ)^(cutoffIndex b), cubicIntegrand b z s) ≤
      2+960*(16/3:ℝ)^4*(1-cubicShellRatio)⁻¹ := by
  let N := cutoffIndex b
  let F := cubicIntegrand b
  have hc : Continuous F.uncurry := cubicIntegrand_continuous b
  have hi (z : ℝ) (a c : ℝ) : IntervalIntegrable (F z) volume a c :=
    (continuous_section hc z).intervalIntegrable _ _
  have hab : (1/4:ℝ) ≤ 3/4 := by norm_num
  have hpow (q : ℕ) : (4:ℝ)^q ≤ 4^(q+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsplit (z : ℝ) : (∫ s in (0:ℝ)..(4:ℝ)^N, F z s) =
      (∫ s in (0:ℝ)..1, F z s)+∑ q ∈ range N, ∫ s in (4:ℝ)^q..4^(q+1), F z s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (4:ℝ)^q)
      (n := N) (fun _ _ => hi z _ _),pow_zero,intervalIntegral.integral_add_adjacent_intervals
      (hi z _ _) (hi z _ _)]
  have hpiece (q : ℕ) : IntervalIntegrable (fun z => ∫ s in (4:ℝ)^q..4^(q+1), F z s) volume (1/4) (3/4) :=
    int_inside hc hab (hpow q)
  have hfin : IntervalIntegrable (fun z => ∑ q ∈ range N, ∫ s in (4:ℝ)^q..4^(q+1), F z s) volume (1/4) (3/4) := by
    convert! IntervalIntegrable.sum (range N) (fun q _ => hpiece q) using 1
    funext z
    simp
  change (∫ z in (1/4:ℝ)..3/4, ∫ s in (0:ℝ)..(4:ℝ)^N,F z s) ≤ _
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (int_inside hc hab (by norm_num : (0:ℝ) ≤ 1))
    hfin, intervalIntegral.integral_finsetSum
    (fun q _ => hpiece q)]
  have hsum : (∑ q ∈ range N, ∫ z in (1/4:ℝ)..3/4, ∫ s in (4:ℝ)^q..4^(q+1), F z s) ≤
      960*(16/3:ℝ)^4*∑ q ∈ range N,cubicShellRatio^q := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_left (cubicShell_le b q (mem_range.mp hq)) (by norm_num : (0:ℝ) ≤ 960)
    exact (cubic_weighted_four_band b q).trans (by linarith only [h])
  have hgeo := (summable_geometric_of_lt_one cubicShellRatio_pos.le cubicShellRatio_lt_one).sum_le_tsum
    (range N) (fun _ _ => pow_nonneg cubicShellRatio_pos.le _)
  rw [tsum_geometric_of_lt_one cubicShellRatio_pos.le cubicShellRatio_lt_one] at hgeo
  exact add_le_add (cubic_low_bound b) (hsum.trans (mul_le_mul_of_nonneg_left hgeo (by positivity)))

/-- Exterior-limit (2) at the exact finite-depth frequency cutoff. -/
theorem cubicSpectrum_finite (b : ℕ) :
    (∫ z in (1/4:ℝ)..3/4, ∫ s in -cubicCutoff b..cubicCutoff b, cubicWeight s*cubicProjection b z s^3) ≤
      cubicSpectrumConstant := by
  let K := cubicCutoff b
  let P := (4:ℝ)^(cutoffIndex b)
  have hk : 0 ≤ K := by dsimp [K,cubicCutoff]; positivity
  let F := cubicIntegrand b
  have hc : Continuous F.uncurry := cubicIntegrand_continuous b
  have hi (z u v : ℝ) : IntervalIntegrable (F z) volume u v := (continuous_section hc z).intervalIntegrable _ _
  have hab : (1/4:ℝ) ≤ 3/4 := by norm_num
  have hkP : K ≤ P := cutoff_le b
  have h (z : ℝ) : (∫ s in -K..K,F z s) ≤ 2*∫ s in (0:ℝ)..P,F z s := by
    have he := intervalIntegral.integral_comp_neg (f := F z) (a := 0) (b := K)
    simp only [neg_zero,cubicIntegrand_neg,F] at he
    have hq := intervalIntegral.integral_mono_interval le_rfl hk hkP
      (Filter.Eventually.of_forall (cubicIntegrand_nonneg b z)) (hi z 0 P)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi z (-K) 0) (hi z 0 K)]
    change (∫ s in -K..0,cubicIntegrand b z s)+(∫ s in (0:ℝ)..K,F z s) ≤ _
    rw [← he]
    linarith only [hq]
  change (∫ z in (1/4:ℝ)..3/4, ∫ s in -K..K,F z s) ≤ _
  have hr := intervalIntegral.integral_mono_on hab (int_inside hc hab (by linarith : -K ≤ K))
    ((int_inside hc hab (hk.trans hkP)).const_mul 2) (fun z _ => h z)
  rw [intervalIntegral.integral_const_mul] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (cubic_positive_bound b) (by norm_num))

end Favard
