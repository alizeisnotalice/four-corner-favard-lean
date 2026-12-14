import Favard.SharpShell
import Favard.SupportFlat
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Recovering the actual support from the shell Laplace law (7) and the
bounded second moment at a comparable remaining depth. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace Favard

/-- The Laplace parameter written in the survival-transform variable. -/
def shellSurvivalParameter (m : ℕ) (A t : ℝ) : ℝ :=
  1 - Real.exp (-(A / ((m : ℝ) * tilt t)))

/-- The transform in (7), multiplied by the natural factor (mp). -/
def normalizedShellLaplace (m : ℕ) (A t : ℝ) : ℝ :=
  (m : ℝ) * tilt t * survivalTransform m t (shellSurvivalParameter m A t)

/-- The survival transform at the exponential parameter is the Laplace
integral of the normalized multiplicity (Z_m). -/
theorem normalizedShellLaplace_eq_integral (m : ℕ) (A t : ℝ) :
    normalizedShellLaplace m A t = (m : ℝ)*tilt t *
      (∫ x : ℝ, 1-Real.exp (-(A/((m : ℝ)*tilt t)) * Z m t x)) := by
  unfold normalizedShellLaplace survivalTransform shellSurvivalParameter
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_sub_cancel, ← Real.exp_nat_mul, supportCount_cast, mul_comm (Z m t x)]

/-- The shell Laplace law (7), for every fixed parameter and depths comparable
to the terminal depth. The quantifiers express uniformity over the power window. -/
def shellLaplaceLaw : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε →
    ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        let a := radius (k+1)
        (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) →
          ∀ m : ℕ, δ * (n : ℝ) ≤ m → m ≤ n →
            (∫ t in (1/2+a)..(1/2+2*a),
              |normalizedShellLaplace m A t - A/(1+A)|) ≤ ε*a

/-- The bounded shell second moment for normalized support at a remaining depth. -/
def shellSupportSecondMoment : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        let a := radius (k+1)
        (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) →
          ∀ l : ℕ, δ * (n : ℝ) ≤ l → l ≤ n →
            (∫ t in (1/2+a)..(1/2+2*a), ((n : ℝ)*tilt t*hit t l)^2) ≤ C*a

private theorem measurable_Z_joint (m : ℕ) : Measurable (fun z : ℝ × ℝ => Z m z.1 z.2) := by
  induction m with
  | zero =>
    exact (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  | succ m ih =>
    have hn : Measurable (fun t : ℝ => normShift t) := by
      unfold normShift
      fun_prop
    simp only [Z_succ]
    have hm {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
        Measurable (fun z : ℝ × ℝ => Z m z.1 (f z)) :=
      ih.comp (measurable_fst.prodMk hf)
    exact (((hm (by fun_prop)).add (hm (by fun_prop))).add (hm (by fun_prop))).add (hm (by fun_prop))

private theorem measurable_survivalTransform_comp (m : ℕ) {v : ℝ → ℝ}
    (hv : Measurable v) : Measurable (fun t => survivalTransform m t (v t)) := by
  have hc : Measurable (fun z : ℝ × ℝ => supportCount m z.1 z.2) := by
    convert (measurable_Z_joint m).nat_floor using 1
    ext z
    rw [← supportCount_cast]
    simp
  have hpow : Measurable (fun z : ℝ × ℝ => (1-v z.1)^(supportCount m z.1 z.2)) :=
    (measurable_const.sub (hv.comp measurable_fst)).pow hc
  exact (measurable_const.sub hpow).stronglyMeasurable.integral_prod_right'.measurable

private theorem survivalTransform_nonneg (m : ℕ) {t v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ survivalTransform m t v := by
  apply integral_nonneg
  intro x
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hv') (by linarith))

private theorem survivalTransform_le_parameter (m : ℕ) {t v : ℝ} (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : survivalTransform m t v ≤ v := by
  calc
    _ ≤ ∫ x, v * Z m t x := by
      apply integral_mono
        (integrable_survivalTransform m ht (sub_nonneg.mpr hv') (by linarith))
        ((integrable_Z m t).const_mul v)
      intro x
      change 1-(1-v)^(supportCount m t x) ≤ v*Z m t x
      rw [← supportCount_cast]
      have hb : (1 - v : ℝ) ^ supportCount m t x ≥ 1 + (supportCount m t x : ℝ) * (-v) := by
        simpa only [sub_eq_add_neg] using
          (one_add_mul_le_pow (a := -v) (by linarith) (supportCount m t x))
      linarith
    _ = v := by rw [integral_const_mul, integral_Z, mul_one]

private theorem parameter_bounds {m : ℕ} {A t : ℝ} (hA : 0 < A)
    (hmp : 0 < (m : ℝ)*tilt t) :
    0 < shellSurvivalParameter m A t ∧ shellSurvivalParameter m A t ≤ 1 ∧
      (A / ((m : ℝ)*tilt t)) / (1 + A / ((m : ℝ)*tilt t)) ≤ shellSurvivalParameter m A t := by
  let x := A / ((m : ℝ)*tilt t)
  have hx : 0 < x := div_pos hA hmp
  change 0 < 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ 1 ∧
    x / (1+x) ≤ 1 - Real.exp (-x)
  have hex : 0 < Real.exp x := Real.exp_pos _
  have h₁ : 0 < 1+x := by positivity
  have h := Real.add_one_le_exp x
  have h' : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h₁ (by linarith)
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)),
    by linarith [Real.exp_pos (-x)], ?_⟩
  have he : x / (1+x) = 1 - 1/(1+x) := by field_simp; ring
  linarith

private theorem survival_ratio_le (m : ℕ) {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (hmp : 0 < (m : ℝ)*tilt t) :
    let v := shellSurvivalParameter m A t
    let G := survivalTransform m t v
    0 ≤ G/v ∧ G/v ≤ 1 ∧ G/v ≤ (1/A + 1/((m : ℝ)*tilt t)) * normalizedShellLaplace m A t := by
  dsimp only
  let M := (m : ℝ)*tilt t
  let v := shellSurvivalParameter m A t
  let G := survivalTransform m t v
  obtain ⟨hv, hv', hv''⟩ := parameter_bounds hA hmp
  have hG := survivalTransform_nonneg m (t := t) hv.le hv'
  have hv₀ : 0 < (A/M)/(1+A/M) := by positivity
  have h := one_div_le_one_div_of_le hv₀ hv''
  change 1/v ≤ 1 / ((A/M)/(1+A/M)) at h
  have hiden : 1 / ((A/M)/(1+A/M)) = (1/A+1/M)*M := by
    field_simp
  rw [hiden] at h
  refine ⟨div_nonneg hG hv.le, (div_le_one hv).mpr (survivalTransform_le_parameter m ht hv.le hv'), ?_⟩
  change G/v ≤ (1/A+1/M)*(M*G)
  calc
    _ = (1/v)*G := by ring
    _ ≤ ((1/A+1/M)*M)*G := mul_le_mul_of_nonneg_right h hG
    _ = _ := by ring

private def flatLoss (p : ℝ) : ℝ := 160*p*Real.log (1/p)

private theorem continuous_flatLoss : Continuous flatLoss := by
  have h : flatLoss = fun p => -(160 * (p * Real.log p)) := by
    ext p
    simp [flatLoss, one_div, Real.log_inv]
    ring
  rw [h]
  exact (continuous_const.mul Real.continuous_mul_log).neg

private theorem tilt_window_bounds {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
    1/2 < t ∧ a/2 ≤ tilt t ∧ tilt t ≤ 2*a := by
  have htl : 1/2 < t := by linarith [ht.1]
  have htu : t ≤ 1 := by linarith [ht.2]
  have hd : 0 < 1+t := by linarith
  refine ⟨htl, ?_, ?_⟩
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr htu), ht.1]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg ha.le (show 0 ≤ t by linarith), ht.2]

private theorem enough_depth_in_window {γ M η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n : ℝ)^(-1+γ) ≤ a → a ≤ (n : ℝ)^(-γ) → ∀ m : ℕ, (n : ℝ)/2 ≤ m →
      ∀ t ∈ Icc (1/2+a) (1/2+2*a), 1/2 < t ∧
        0 < tilt t ∧ tilt t ≤ 1/64 ∧
        M ≤ (m : ℝ)*tilt t ∧ 0 ≤ flatLoss (tilt t) ∧ flatLoss (tilt t) ≤ η := by
  have hf : Tendsto flatLoss (𝓝 0) (𝓝 0) := by
    simpa [flatLoss] using (continuous_flatLoss.continuousAt (x := 0)).tendsto
  have hsmall := (Metric.tendsto_nhds_nhds.mp hf) η hη
  obtain ⟨r, hr, hr'⟩ := hsmall
  have hnlow := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hnup := (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hnlow.eventually_ge_atTop (4*M),
    hnup.eventually_lt_const (lt_min (by norm_num : (0:ℝ) < 1/128)
      (by positivity : 0 < r/2))] with n hn hnlow hnup
  change 4*M ≤ (n : ℝ)^γ at hnlow
  change (n : ℝ)^(-γ) < min (1/128) (r/2) at hnup
  intro a hal hau m hm t ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn' _).trans_le hal
  have ha' : a ≤ 1/4 := by linarith [hnup.trans_le (min_le_left _ _)]
  obtain ⟨hlt, hpl, hpu⟩ := tilt_window_bounds ha ha' ht
  have hp : 0 < tilt t := by linarith
  have hp' : tilt t ≤ 1/64 := by linarith [hnup.trans_le (min_le_left _ _)]
  have hnid : (n : ℝ) * (n : ℝ)^(-1+γ) = (n : ℝ)^γ := by
    calc
      (n : ℝ) * (n : ℝ)^(-1+γ) = (n : ℝ)^(1:ℝ) * (n : ℝ)^(-1+γ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hm' : M ≤ (m : ℝ)*tilt t := by
    have h₁ := mul_le_mul_of_nonneg_left hal hn'.le
    rw [hnid] at h₁
    have h₂ := mul_le_mul hm hpl (by positivity : 0 ≤ a/2) (Nat.cast_nonneg m)
    linarith
  have hlog : 0 ≤ Real.log (1/tilt t) :=
    Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  have hpos : 0 ≤ flatLoss (tilt t) := by unfold flatLoss; positivity
  have hrp : dist (tilt t) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp]
    linarith [hnup.trans_le (min_le_right _ _)]
  refine ⟨hlt, hp, hp', hm', hpos, ?_⟩
  have hs := hr' hrp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hs
  exact hs.le

private theorem recovery_depth_split {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ m l : ℕ, l+m = n ∧ (e/4)*(n : ℝ) ≤ l ∧
      l ≤ n ∧ (n : ℝ)/2 ≤ m ∧ m ≤ n ∧ (n : ℝ) ≤ (1+e)*m := by
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hlim.eventually_ge_atTop (4/e)] with n hn
  let l := ⌊e*(n : ℝ)/2⌋₊
  let m := n-l
  have hl₀ : (l : ℝ) ≤ e*(n : ℝ)/2 := Nat.floor_le (by positivity)
  have hl₁ : e*(n : ℝ)/2 < (l : ℝ)+1 := Nat.lt_floor_add_one _
  have hn' := (div_le_iff₀ he).mp hn
  have hln : (l : ℝ) ≤ (n : ℝ)/2 := by
    linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) n)]
  have hln' : l ≤ n := by exact_mod_cast (show (l : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨m, l, Nat.add_sub_of_le hln', by linarith, hln', ?_, Nat.sub_le _ _, ?_⟩
  · dsimp [m]
    rw [Nat.cast_sub hln']
    linarith
  · have hm : (n : ℝ)/2 ≤ m := by dsimp [m]; rw [Nat.cast_sub hln']; linarith
    have hle : (l : ℝ) ≤ e*(m : ℝ) :=
      hl₀.trans (by simpa [mul_div_assoc, mul_comm] using mul_le_mul_of_nonneg_left hm he.le)
    dsimp [m] at hle ⊢
    rw [Nat.cast_sub hln'] at hle ⊢
    linarith

theorem intervalIntegrable_normalizedShellLaplace {a A : ℝ} {m : ℕ}
    (ha : 0 < a) (hA : 0 < A)
    (h : ∀ t ∈ Icc (1/2+a) (1/2+2*a), 0 < (m : ℝ)*tilt t ∧ tilt t ≤ 1) :
    IntervalIntegrable (normalizedShellLaplace m A) volume (1/2+a) (1/2+2*a) := by
  have hp : Measurable tilt := by unfold tilt; fun_prop
  have hv : Measurable (shellSurvivalParameter m A) := by
    unfold shellSurvivalParameter
    exact measurable_const.sub (((measurable_const.div (measurable_const.mul hp)).neg).exp)
  have hm : Measurable (normalizedShellLaplace m A) :=
    (measurable_const.mul hp).mul (measurable_survivalTransform_comp m hv)
  apply (intervalIntegrable_const (a := 1/2+a) (b := 1/2+2*a) (c := (m : ℝ))).mono_fun'
    hm.aestronglyMeasurable
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Icc (1/2+a) (1/2+2*a) := ⟨ht.1.le, ht.2⟩
  obtain ⟨hmp, hp'⟩ := h t ht'
  have ht₀ : 0 ≤ t := by linarith [ht'.1]
  obtain ⟨hv₀, hv₁, _⟩ := parameter_bounds hA hmp
  rw [Real.norm_eq_abs, normalizedShellLaplace,
    abs_of_nonneg (mul_nonneg hmp.le (survivalTransform_nonneg m (t := t) hv₀.le hv₁))]
  calc
    _ ≤ (m : ℝ)*tilt t*1 :=
      mul_le_mul_of_nonneg_left ((survivalTransform_le_hit m ht₀ hv₀.le hv₁).trans (hit_le_one ht₀ m))
        hmp.le
    _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (Nat.cast_nonneg m) hp'

private theorem continuousOn_normalized_hit {a : ℝ} (ha : 0 < a) (n l : ℕ) :
    ContinuousOn (fun t => (n : ℝ)*tilt t*hit t l) (Icc (1/2+a) (1/2+2*a)) := by
  have hd (t : ℝ) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) : 1+t ≠ 0 := by linarith [ht.1]
  exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
    (continuousOn_const.add continuousOn_id) hd)).mul
    ((continuous_slopeLength l).continuousOn.div (continuousOn_const.add continuousOn_id) hd)

private theorem intervalL1_of_bounds {a e b C c : ℝ} {f g L X : ℝ → ℝ}
    (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) (hbc : b*C ≤ e/2)
    (hc : c ≤ 1) (hc' : 1-c ≤ e)
    (hf : IntervalIntegrable f volume (1/2+a) (1/2+2*a))
    (hg : IntervalIntegrable g volume (1/2+a) (1/2+2*a))
    (hL : IntervalIntegrable L volume (1/2+a) (1/2+2*a))
    (hX : IntervalIntegrable (fun t => (X t)^2) volume (1/2+a) (1/2+2*a))
    (hgi : (∫ t in (1/2+a)..(1/2+2*a), |g t-c|) ≤ e*a)
    (hLi : (∫ t in (1/2+a)..(1/2+2*a), |L t-c|) ≤ e*a)
    (hXi : (∫ t in (1/2+a)..(1/2+2*a), (X t)^2) ≤ C*a)
    (hl : ∀ t ∈ Icc (1/2+a) (1/2+2*a), g t ≤ f t)
    (hu : ∀ t ∈ Icc (1/2+a) (1/2+2*a),
      f t ≤ (1+e+e/8)*L t + b*(X t)^2 + e/4) :
    (∫ t in (1/2+a)..(1/2+2*a), |f t-1|) ≤ 8*e*a := by
  let d := 1+e+e/8
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  have hgi' : IntervalIntegrable (fun t => |g t-c|) volume (1/2+a) (1/2+2*a) :=
    (hg.sub intervalIntegrable_const).abs
  have hLi' : IntervalIntegrable (fun t => |L t-c|) volume (1/2+a) (1/2+2*a) :=
    (hL.sub intervalIntegrable_const).abs
  calc
    _ ≤ ∫ t in (1/2+a)..(1/2+2*a),
        d*|L t-c| + b*(X t)^2 + 2*|g t-c| + (27*e/8) := by
      apply intervalIntegral.integral_mono_on hab (hf.sub intervalIntegrable_const).abs
        ((((hLi'.const_mul d).add (hX.const_mul b)).add (hgi'.const_mul 2)).add
          intervalIntegrable_const)
      intro t ht
      have hlo : 1 - f t ≤ |g t-c| + e := by linarith [hl t ht, neg_abs_le (g t-c)]
      have habs : |f t-1| ≤ f t-1 + 2*(|g t-c|+e) := by
        apply abs_le.mpr
        constructor <;> linarith [abs_nonneg (g t-c)]
      have hLu : L t ≤ |L t-c|+1 := by linarith [le_abs_self (L t-c)]
      have hLmul := mul_le_mul_of_nonneg_left hLu hd
      dsimp [d] at hLmul ⊢
      linarith [hu t ht]
    _ = d * (∫ t in (1/2+a)..(1/2+2*a), |L t-c|) +
        b * (∫ t in (1/2+a)..(1/2+2*a), (X t)^2) +
        2 * (∫ t in (1/2+a)..(1/2+2*a), |g t-c|) + (27*e/8)*a := by
      rw [intervalIntegral.integral_add (((hLi'.const_mul d).add (hX.const_mul b)).add
          (hgi'.const_mul 2)) intervalIntegrable_const,
        intervalIntegral.integral_add ((hLi'.const_mul d).add (hX.const_mul b)) (hgi'.const_mul 2),
        intervalIntegral.integral_add (hLi'.const_mul d) (hX.const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ d*(e*a) + b*(C*a) + 2*(e*a) + (27*e/8)*a := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ ha.le
      dsimp [d]
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]

/-- The actual support recovers its normalized unit mean in shell L¹
from the Laplace law and the bounded support second moment. -/
theorem normalizedShellRecovery_of_laplaceLaw (hLaw : shellLaplaceLaw)
    (hMoment : shellSupportSecondMoment) : normalizedShellRecovery := by
  intro ε hε γ hγ hγ'
  let e := min 1 (ε/8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 1 := min_le_left _ _
  have heε : e ≤ ε/8 := min_le_right _ _
  obtain ⟨C, hC, hMom⟩ := hMoment γ hγ hγ' (e/4) (by positivity) (by linarith)
  let b := e/(2*(C+1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbc : b*C ≤ e/2 := by
    have hd : 0 < 2*(C+1) := by positivity
    dsimp [b]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    linarith
  let A := max (8/(b*e)) (1/e)
  have hA : 0 < A := (show 0 < 1/e by positivity).trans_le (le_max_right _ _)
  have hAe : 1/A ≤ b*e/8 := by
    calc
      _ ≤ 1/(8/(b*e)) := one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
      _ = _ := by field_simp
  have hA₁ : 1/A ≤ e := by
    calc
      _ ≤ 1/(1/e) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = _ := by simp
  let c := A/(1+A)
  have hc : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc' : 1 - c ≤ e := by
    have h := one_div_le_one_div_of_le hA (show A ≤ 1+A by linarith)
    have hid : 1 - c = 1/(1+A) := by dsimp [c]; field_simp; ring
    exact hid ▸ h.trans hA₁
  have hLap := hLaw A hA e he γ hγ hγ' (1/2) (by norm_num) (by norm_num)
  have hGeo := enough_depth_in_window (M := 8/(b*e)) hγ (show 0 < b*e/2 by positivity)
  filter_upwards [hLap, hMom, hGeo, recovery_depth_split he he'] with n hnL hnX hnG hnD
  intro k hal hau
  let a := radius (k+1)
  have ha : 0 < a := by dsimp [a, radius]; positivity
  obtain ⟨m, l, hsum, hl₁, hl₂, hm₁, hm₂, hnm⟩ := hnD
  have hn₁ : (n : ℝ)/2 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := hnG a hal hau n hn₁
  have hL := hnG a hal hau m hm₁
  let f (t : ℝ) := (n : ℝ)*tilt t*hit t n
  let X (t : ℝ) := (n : ℝ)*tilt t*hit t l
  let g := normalizedShellLaplace n A
  let L := normalizedShellLaplace m A
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  have hfI : IntervalIntegrable f volume (1/2+a) (1/2+2*a) :=
    (continuousOn_normalized_hit ha n n).intervalIntegrable_of_Icc hab
  have hXI : IntervalIntegrable (fun t => (X t)^2) volume (1/2+a) (1/2+2*a) :=
    ((continuousOn_normalized_hit ha n l).pow 2).intervalIntegrable_of_Icc hab
  have hgI : IntervalIntegrable g volume (1/2+a) (1/2+2*a) := by
    apply intervalIntegrable_normalizedShellLaplace ha hA
    intro t ht
    have h := hg t ht
    exact ⟨(show 0 < 8/(b*e) by positivity).trans_le h.2.2.2.1, by linarith [h.2.2.1]⟩
  have hLI : IntervalIntegrable L volume (1/2+a) (1/2+2*a) := by
    apply intervalIntegrable_normalizedShellLaplace ha hA
    intro t ht
    have h := hL t ht
    exact ⟨(show 0 < 8/(b*e) by positivity).trans_le h.2.2.2.1, by linarith [h.2.2.1]⟩
  have hgl (t : ℝ) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) : g t ≤ f t := by
    obtain ⟨htl, hp, _, hNp, _, _⟩ := hg t ht
    obtain ⟨hv, hv', _⟩ := parameter_bounds hA ((show 0 < 8/(b*e) by positivity).trans_le hNp)
    exact mul_le_mul_of_nonneg_left (survivalTransform_le_hit n (by linarith) hv.le hv')
      (mul_nonneg (Nat.cast_nonneg n) hp.le)
  have hfu (t : ℝ) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
      f t ≤ (1+e+e/8)*L t + b*(X t)^2 + e/4 := by
    obtain ⟨htl, hp, hsmall, hMp, hr₀, hr₁⟩ := hL t ht
    let v := shellSurvivalParameter m A t
    let G := survivalTransform m t v
    let q := G/v
    let r := flatLoss (tilt t)
    have hmp : 0 < (m : ℝ)*tilt t := (show 0 < 8/(b*e) by positivity).trans_le hMp
    obtain ⟨hv, hv', _⟩ := parameter_bounds hA hmp
    obtain ⟨hq₀, hq₁, hq⟩ := survival_ratio_le m hA (show 0 ≤ t by linarith) hmp
    have hG := survivalTransform_nonneg m (t := t) hv.le hv'
    have hnG' : (n : ℝ)*tilt t*G ≤ (1+e)*L t := by
      dsimp [L, normalizedShellLaplace]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnm hp.le) hG
      convert h using 1
      ring
    have hcoef : 1/((m : ℝ)*tilt t) ≤ b*e/8 := by
      calc
        _ ≤ 1/(8/(b*e)) := one_div_le_one_div_of_le (by positivity) hMp
        _ = _ := by field_simp
    have hq' : q ≤ (b*e/4)*L t := by
      change q ≤ (1/A + 1/((m : ℝ)*tilt t)) * L t at hq
      exact hq.trans (mul_le_mul_of_nonneg_right (by linarith [hAe, hcoef])
        (mul_nonneg hmp.le hG))
    have hb' : b ≤ e/2 := by
      dsimp [b]
      apply (div_le_iff₀ (by positivity : 0 < 2*(C+1))).mpr
      nlinarith
    have hr₂ : r ≤ 1 := by
      have h := mul_le_mul hb' he' he.le (by positivity : 0 ≤ e/2)
      dsimp only [r]
      linarith
    change 0 ≤ q at hq₀
    change q ≤ 1 at hq₁
    have hqr : (q+r)^2 ≤ 2*(q+r) := by
      have h₁ : 0 ≤ q+r := add_nonneg hq₀ hr₀
      have h₂ : 0 ≤ 2-(q+r) := by linarith
      nlinarith [mul_nonneg h₁ h₂]
    have hprod : X t*(q+r) ≤ b*(X t)^2 + e/8*L t + e/4 := by
      have h₁ : 4*b*(X t*(q+r)) ≤ 4*b*(b*(X t)^2) + (q+r)^2 := by
        nlinarith only [sq_nonneg (2*b*X t-(q+r))]
      have h₂ : (q+r)^2 ≤ 4*b*(e/8*L t+e/4) := by
        change r ≤ b*e/2 at hr₁
        nlinarith only [hqr, hq', hr₁]
      have h₃ : 4*b*(X t*(q+r)) ≤ 4*b*(b*(X t)^2 + e/8*L t + e/4) := by linarith
      exact le_of_mul_le_mul_left h₃ (by positivity : 0 < 4*b)
    have hstep := (hit_le_survivalTransform (r := l) m htl hsmall hv hv').trans
      (min_le_right _ _)
    rw [hsum] at hstep
    have hstep' : f t ≤ (n : ℝ)*tilt t*G + X t*(q+r) := by
      have h := mul_le_mul_of_nonneg_left hstep (mul_nonneg (Nat.cast_nonneg n) hp.le)
      convert h using 1
      dsimp [f, X, q, r, G, v, flatLoss]
      ring
    linarith [hstep', hnG', hprod]
  have herr : (∫ t in (1/2+a)..(1/2+2*a), |f t-1|) ≤ 8*e*a :=
    intervalL1_of_bounds ha he he' hb hbc hc hc' hfI hgI hLI hXI
      (hnL k hal hau n (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl)
      (hnL k hal hau m (by linarith [hm₁]) hm₂) (hnX k hal hau l hl₁ hl₂) hgl hfu
  change (∫ t in (1/2+a)..(1/2+2*a), |f t-1|) / a ≤ ε
  apply (div_le_iff₀ ha).mpr (herr.trans _)
  exact mul_le_mul_of_nonneg_right (by linarith) ha.le

end Favard
