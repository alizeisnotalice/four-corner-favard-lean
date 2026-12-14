import Favard.RateMajorant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Relative control of the near-angle rates and energies outside a small exceptional set. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

/-- The simultaneous relative error of the limit, finite increments, and finite energies. -/
def nearTypicalRatios (ε t : ℝ) : Prop :=
  |limitingRate t / tilt t - 1| ≤ ε ∧
    ∀ j : ℕ, |energyIncrement j t / tilt t - 1| ≤ ε ∧
      |energy j t / (1 + 2*(j:ℝ)*tilt t) - 1| ≤ ε

private theorem nearTypicalRatios_mono {ε ε' t : ℝ} (h : nearTypicalRatios ε t) (hle : ε ≤ ε') :
    nearTypicalRatios ε' t :=
  ⟨h.1.trans hle, fun j => ⟨(h.2 j).1.trans hle, (h.2 j).2.trans hle⟩⟩

private theorem relative_energy_le {ε t : ℝ} (hε : 0 ≤ ε) (hp : 0 < tilt t)
    (hi : ∀ j : ℕ, |energyIncrement j t / tilt t - 1| ≤ ε) (k : ℕ) :
    |energy k t / (1+2*(k:ℝ)*tilt t) - 1| ≤ ε := by
  let p := tilt t
  have hden : 0 < 1 + 2*(k:ℝ)*p := by positivity
  have hp' : p ≠ 0 := ne_of_gt hp
  have hpoint (j : ℕ) : |energyIncrement j t - p| ≤ p*ε := by
    rw [show energyIncrement j t - p = p*(energyIncrement j t/p-1) by field_simp [hp'],
      abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hi j) hp.le
  have hsum : |∑ j ∈ Finset.range k, (energyIncrement j t - p)| ≤ (k:ℝ)*(p*ε) := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, |energyIncrement j t - p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, p*ε := Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by simp
  have he : energy k t / (1+2*(k:ℝ)*p)-1 =
      2*(∑ j ∈ Finset.range k, (energyIncrement j t-p))/(1+2*(k:ℝ)*p) := by
    rw [energy_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hden.ne']
    ring
  change |energy k t / (1+2*(k:ℝ)*p)-1| ≤ ε
  rw [he, abs_div, abs_mul, abs_of_pos hden, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ hden).mpr <| (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans
    (by nlinarith only [hε])

private theorem exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) (B : ℝ) (hB : x ≤ B) :
    Real.exp x - 1 ≤ x * Real.exp B := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hh : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) hx)

private theorem relative_increment_le {t p a K L : ℝ} (ht₀ : 1/2 ≤ t) (ht₁ : t ≤ 1)
    (hp : p = tilt t) (hp₀ : 0 < p) (hp₁ : p ≤ 2*a) (hp₂ : p ≤ 1/24)
    (hK : 0 < K) (hL : 0 ≤ L) (haL : a*L ≤ 1)
    (j : ℕ) (hj : (j:ℝ) ≤ K*L) :
    |energyIncrement j t/p-1| ≤ (48*K*Real.exp (48*K)) * (a*L) := by
  have h := energyIncrement_tent_bounds j ht₀ ht₁ (by simpa only [hp, tilt] using hp₂)
  change tilt t*(1-24*tilt t)^j ≤ energyIncrement j t ∧ energyIncrement j t ≤ tilt t*(1+24*tilt t)^j at h
  rw [← hp] at h
  let x := 24*p*(j:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxa : x ≤ (48*K)*(a*L) := by
    have h₁ := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 24*p)
    have h₂ := mul_le_mul_of_nonneg_right (show 24*p ≤ 48*a by linarith) (mul_nonneg hK.le hL)
    dsimp [x]
    nlinarith only [h₁,h₂]
  have hxB : x ≤ 48*K := hxa.trans (mul_le_of_le_one_right (by positivity) haL)
  have hlow : 1-x ≤ energyIncrement j t/p := by
    have hj' := one_add_mul_le_pow (a := -24*p) (by linarith : -2 ≤ -24*p) j
    have hp' : (1-24*p)^j ≤ energyIncrement j t/p :=
      (le_div_iff₀ hp₀).mpr (by simpa only [mul_comm] using h.1)
    exact (show 1-x ≤ (1-24*p)^j by simpa only [x, sub_eq_add_neg, neg_mul, mul_comm (j:ℝ), mul_neg, neg_mul] using hj').trans hp'
  have hupp : energyIncrement j t/p ≤ Real.exp x := by
    refine ((div_le_iff₀ hp₀).mpr (by simpa only [mul_comm] using h.2)).trans ?_
    dsimp [x]
    rw [mul_comm (24*p), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (24*p)]) j
  have hB : x*Real.exp (48*K) ≤ (48*K*Real.exp (48*K))*(a*L) := by
    have hh := mul_le_mul_of_nonneg_right hxa (Real.exp_pos (48*K)).le
    convert hh using 1
    ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hh := (le_mul_of_one_le_right hx (Real.one_le_exp (by positivity : 0 ≤ 48*K))).trans hB
    linarith only [hlow, hh]
  · exact ((sub_le_sub_right hupp 1).trans (exp_sub_one_le hx _ hxB)).trans hB

/-- Typical near-angle slopes across logarithmic scales, with a prescribed power bound
on the exceptional fraction. The weaker upper restriction `a * log n ≤ 1` suffices. -/
theorem nearTypical_log_scale (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, Real.exp 48 ≤ n → ∀ a : ℝ,
      n⁻¹ ≤ a → a ≤ 1/4 → a * Real.log n ≤ 1 →
      (volume.restrict (Ioc (1/2+a) (1/2+2*a))).real
        {t | ¬nearTypicalRatios (C*a*Real.log n) t} ≤ a * n^(-M) := by
  obtain ⟨θ, W, hθ₀, hθ₁, hW, hW₀, htail⟩ := angular_rate_majorant
  let decay := -Real.log θ
  have hdecay : 0 < decay := neg_pos.mpr (Real.log_neg hθ₀ hθ₁)
  let B := ∫ t in Ioc (1/2:ℝ) 1, W t
  have hB : 0 ≤ B := integral_nonneg hW₀
  let A := 1+B
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  let K := (M+3+Real.log A)/decay + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let C := 48*K*Real.exp (48*K) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn a hna ha₁ haL
  have hn₀ : 0 < n := (Real.exp_pos 48).trans_le hn
  have ha : 0 < a := (inv_pos.mpr hn₀).trans_le hna
  let L := Real.log n
  have hL : 48 ≤ L := (Real.le_log_iff_exp_le hn₀).mpr hn
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have ha₄₈ : 48*a ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hL ha.le, haL]
  let T := A * Real.exp ((M+1)*L)
  have hT : 0 < T := mul_pos hApos (Real.exp_pos _)
  let m := ⌈((M+3)*L+Real.log A)/decay⌉₊
  have hml : (M+3)*L+Real.log A ≤ decay*(m:ℝ) := by
    have hh := (div_le_iff₀ hdecay).mp (Nat.le_ceil (((M+3)*L+Real.log A)/decay))
    simpa only [m,mul_comm] using hh
  have hmu : (m:ℝ) ≤ K*L := by
    have harg : 0 ≤ ((M+3)*L+Real.log A)/decay := by positivity
    calc
      _ ≤ ((M+3)*L+Real.log A)/decay+1 := (Nat.ceil_lt_add_one harg).le
      _ ≤ ((M+3)*L+Real.log A*L)/decay+L := add_le_add
        (div_le_div_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_right hlogA hL₁)) hdecay.le) hL₁
      _ = _ := by dsimp [K]; ring
  have hθm : θ^m = Real.exp (-decay*(m:ℝ)) := by
    rw [← Real.exp_log hθ₀, ← Real.exp_nat_mul]
    congr 1
    dsimp [decay]
    ring
  have hsmall : T*θ^m ≤ n⁻¹^2 := by
    calc
      _ = Real.exp (Real.log A + (M+1)*L - decay*(m:ℝ)) := by
        rw [hθm, show Real.log A+(M+1)*L-decay*(m:ℝ) =
          Real.log A+((M+1)*L + -decay*(m:ℝ)) by ring, Real.exp_add, Real.exp_add, Real.exp_log hApos]
        dsimp [T]
        ring
      _ ≤ Real.exp (-2*L) := Real.exp_le_exp.mpr (by linarith only [hml])
      _ = _ := by
        rw [show -2*L = (2:ℕ)*(-L) by norm_num, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hn₀]
  let S := Ioc (1/2+a) (1/2+2*a)
  let μ := volume.restrict S
  have : IsFiniteMeasure μ := by dsimp [μ, S]; infer_instance
  have hS : S ⊆ Ioc (1/2 : ℝ) 1 := Ioc_subset_Ioc (by linarith) (by linarith)
  have hWs : Integrable W μ := hW.mono_set hS
  have hsub : {t | ¬nearTypicalRatios (C*a*L) t} ≤ᵐ[μ] {t | T ≤ W t} := by
    have htS := htail.filter_mono (ae_mono (Measure.restrict_mono_set volume hS))
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S), htS] with t ht htTail
    intro hfail
    by_contra hcut
    have hWcut : W t ≤ T := (lt_of_not_ge hcut).le
    have htI := hS ht
    let p := tilt t
    have hden : 0 < 1+t := by linarith [htI.1]
    have hp₀ : a/2 ≤ p := (le_div_iff₀ hden).mpr (by
      nlinarith only [ht.1, mul_nonneg ha.le (sub_nonneg.mpr htI.2)])
    have hp₁ : p ≤ 2*a := (div_le_iff₀ hden).mpr (by
      nlinarith only [ht.2, mul_nonneg ha.le (show 0 ≤ t by linarith [htI.1])])
    have hp : 0 < p := by linarith
    have hp₂ : p ≤ 1/24 := by linarith
    have htailSmall : W t*θ^m ≤ p*(2*(a*L)) := by
      calc
        _ ≤ T*θ^m := mul_le_mul_of_nonneg_right hWcut (pow_nonneg hθ₀.le _)
        _ ≤ n⁻¹^2 := hsmall
        _ ≤ a^2 := pow_le_pow_left₀ (inv_nonneg.mpr hn₀.le) hna _
        _ ≤ p*(2*a) := by nlinarith only [mul_le_mul_of_nonneg_right hp₀ ha.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hL₁ ha.le]) hp.le
    have hfinite (j : ℕ) (hj : j ≤ m) :
        |energyIncrement j t/p-1| ≤ (48*K*Real.exp (48*K)) * (a*L) :=
      relative_increment_le htI.1.le htI.2 rfl hp hp₁ hp₂ hK hL₀ haL j
        ((Nat.cast_le.mpr hj).trans hmu)
    have hsmallRel {v : ℝ} (hv : |v-energyIncrement m t| ≤ W t*θ^m) :
        |v/p-energyIncrement m t/p| ≤ 2*(a*L) := by
      rw [← sub_div, abs_div, abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hv.trans htailSmall)
    have hadd {v : ℝ} (hv : |v/p-energyIncrement m t/p| ≤ 2*(a*L)) : |v/p-1| ≤ C*a*L := by
      calc
        _ = |(v/p-energyIncrement m t/p)+(energyIncrement m t/p-1)| := by congr 1; ring
        _ ≤ |v/p-energyIncrement m t/p|+|energyIncrement m t/p-1| := abs_add_le _ _
        _ ≤ 2*(a*L)+(48*K*Real.exp (48*K))*(a*L) := add_le_add hv (hfinite m le_rfl)
        _ = _ := by dsimp [C]; ring
    have hD (j : ℕ) : |energyIncrement j t/p-1| ≤ C*a*L := by
      rcases le_total j m with h | h
      · exact (hfinite j h).trans (by dsimp [C]; nlinarith only [mul_nonneg ha.le hL₀])
      · exact hadd (hsmallRel ((htTail m).1 j h))
    exact hfail ⟨hadd (hsmallRel (htTail m).2), fun j =>
      ⟨hD j, relative_energy_le (by positivity) hp hD j⟩⟩
  have hMark : T*μ.real {t | T ≤ W t} ≤ B :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hW₀) hWs T).trans
      (setIntegral_mono_set hW (ae_of_all _ hW₀) hS.eventuallySubset)
  have hMarkExp : μ.real {t | T ≤ W t} ≤ Real.exp (-(M+1)*L) := by
    refine le_of_mul_le_mul_left (hMark.trans ?_) hT
    calc
      B ≤ A := by dsimp [A]; linarith
      _ = T*Real.exp (-(M+1)*L) := by
        dsimp [T]
        rw [mul_assoc, ← Real.exp_add, show (M+1)*L + -(M+1)*L = 0 by ring, Real.exp_zero, mul_one]
  have hExp : Real.exp (-(M+1)*L) = n⁻¹*n^(-M) := by
    rw [show -(M+1)*L = -L + L*(-M) by ring, Real.exp_add, Real.exp_neg]
    dsimp only [L]
    rw [Real.exp_log hn₀, ← Real.rpow_def_of_pos hn₀]
  change μ.real {t | ¬nearTypicalRatios (C*a*L) t} ≤ a*n^(-M)
  exact ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans hMarkExp).trans
    (by rw [hExp]; exact mul_le_mul_of_nonneg_right hna (Real.rpow_nonneg hn₀.le _))

/-- Equation (4) on the logarithmic window `1/n ≤ a ≤ 1/(log n)^2`. -/
theorem nearTypical_log_window (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, Real.exp 48 ≤ n → ∀ a : ℝ,
      n⁻¹ ≤ a → a ≤ (Real.log n)⁻¹^2 →
      (volume.restrict (Ioc (1/2+a) (1/2+2*a))).real
        {t | ¬nearTypicalRatios (C*a*Real.log n) t} ≤ a * n^(-M) := by
  obtain ⟨C, hC, h⟩ := nearTypical_log_scale M hM
  refine ⟨C, hC, ?_⟩
  intro n hn a hna hau
  have hn₀ : 0 < n := (Real.exp_pos 48).trans_le hn
  have hL := (Real.le_log_iff_exp_le hn₀).mpr hn
  have hL₀ : 0 < Real.log n := by linarith
  have hi : (Real.log n)⁻¹ ≤ 1/2 := by
    rw [← one_div, div_le_iff₀ hL₀]
    linarith
  have ha₁ : a ≤ 1/4 := hau.trans (by
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) hi 2
    norm_num at hsq ⊢
    exact hsq)
  have haL : a*Real.log n ≤ 1 := by
    calc
      _ ≤ (Real.log n)⁻¹^2 * Real.log n := mul_le_mul_of_nonneg_right hau hL₀.le
      _ = (Real.log n)⁻¹ := by field_simp [hL₀.ne']
      _ ≤ _ := hi.trans (by norm_num)
  exact h n hn a hna ha₁ haL

/-- On any fixed power window, all three relative errors tend uniformly to zero
outside a fraction at most `n⁻ᴹ` of each shell. -/
theorem nearTypical_power_window {γ : ℝ} (hγ : 0 < γ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ in atTop, ∀ a : ℝ, n^(-1+γ) ≤ a → a ≤ n^(-γ) →
      (volume.restrict (Ioc (1/2+a) (1/2+2*a))).real
        {t | ¬nearTypicalRatios (C*n^(-γ/2)) t} ≤ a * n^(-M) := by
  obtain ⟨C, hC, h⟩ := nearTypical_log_scale M hM
  refine ⟨C, hC, ?_⟩
  have hrpow : ∀ᶠ n : ℝ in atTop, n^(-γ) < 1/4 :=
    (tendsto_rpow_neg_atTop hγ).eventually_lt_const (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (show 0 < γ/2 by positivity)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop (Real.exp 48), hrpow, hlog] with n hn hsmall hlog
  intro a hla hau
  have hn₁ : 1 ≤ n := (Real.one_le_exp (by norm_num)).trans hn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
  have hL := Real.log_nonneg hn₁
  have hl : n⁻¹ ≤ a := by
    have hp := Real.rpow_le_rpow_of_exponent_le hn₁ (show (-1:ℝ) ≤ -1+γ by linarith)
    rw [Real.rpow_neg_one] at hp
    exact hp.trans hla
  have hlog' : Real.log n ≤ n^(γ/2) := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hL,
      abs_of_nonneg (Real.rpow_nonneg hn₀.le (γ/2))] using hlog
  have haL : a*Real.log n ≤ n^(-γ/2) := by
    calc
      _ ≤ n^(-γ)*Real.log n := mul_le_mul_of_nonneg_right hau hL
      _ ≤ n^(-γ)*n^(γ/2) := mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hn₀.le _)
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  have hpow : n^(-γ/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)
  have hbasic := h n hn a hl (hau.trans hsmall.le) (haL.trans hpow)
  let μ := volume.restrict (Ioc (1/2+a) (1/2+2*a))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hε : C*a*Real.log n ≤ C*n^(-γ/2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left haL hC.le
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)).trans hbasic
  intro t ht hgood
  exact ht (nearTypicalRatios_mono hgood hε)

end Favard
