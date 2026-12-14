import Favard.NearSupportMomentDelay
import Favard.NearTypical

/-! A uniform shell square moment for the support at a depth comparable to the horizon. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

private def supportDelayK : ℝ := 1920/Real.log 4 + 2/Real.log 2

private def supportGoodBound (δ : ℝ) : ℝ := 114688*(1+4*(1+4*supportDelayK))/δ

private theorem near_support_good_bound {n l : ℕ} (hn : 2 ≤ n) (hln : l ≤ n)
    {δ a t : ℝ} (hδ : 0 < δ) (hdepth : δ*(n:ℝ) ≤ l)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (haL : a*Real.log n ≤ 1)
    (hp : 0 < tilt t) (hp₁ : tilt t ≤ 2*a) (hgood : nearTypicalRatios (1/2) t)
    (hstop : 0 < limitingRate t → stopBudget n t (1 + energy (delayDepth n+1) t / limitingRate t)) :
    (n:ℝ)*tilt t*hit t l ≤ supportGoodBound δ := by
  let p := tilt t
  let r := delayDepth n+1
  let D := limitingRate t
  let H := 1+energy r t/D
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl₀ : 0 < l := by
    have h := (mul_pos hδ hn₀).trans_le hdepth
    exact_mod_cast h
  have hpU : p ≤ 1 := by
    unfold p tilt
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hDlow : p/2 ≤ D := by
    have h : 1/2 ≤ D/p := by have hc := (abs_le.mp hgood.1).1; linarith
    have hd := (le_div_iff₀ hp).mp h
    linarith
  have hD : 0 < D := (by positivity : 0 < p/2).trans_le hDlow
  have hpD : p/D ≤ 2 := (div_le_iff₀ hD).mpr (by linarith)
  have hR : (r:ℝ) ≤ supportDelayK * Real.log n := by
    simpa only [r, supportDelayK, Nat.cast_add, Nat.cast_one] using delayDepth_bound hn
  have hRp : (r:ℝ)*p ≤ 2*supportDelayK := by
    have hK : 0 ≤ supportDelayK := by unfold supportDelayK; positivity
    calc
      _ ≤ (supportDelayK*Real.log n)*(2*a) :=
        mul_le_mul hR hp₁ hp.le (le_trans (Nat.cast_nonneg r) hR)
      _ = (2*supportDelayK)*(a*Real.log n) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) haL
  have hE : energy r t ≤ 2*(1+4*supportDelayK) := by
    have hratio : energy r t / (1+2*(r:ℝ)*p) ≤ 3/2 := by
      have h := (abs_le.mp (hgood.2 r).2).2
      linarith
    have he := (div_le_iff₀ (by positivity : 0 < 1+2*(r:ℝ)*p)).mp hratio
    have hK : 0 ≤ supportDelayK := by unfold supportDelayK; positivity
    nlinarith only [he,hRp,hK]
  have hE₀ : 0 ≤ energy r t := zero_le_one.trans (energy_ge_one r t)
  have hHp : p*H ≤ 1+4*(1+4*supportDelayK) := by
    unfold H
    rw [mul_add, mul_one, show p*(energy r t/D) = (p/D)*energy r t by ring]
    have he := (mul_le_mul_of_nonneg_right hpD hE₀).trans
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2))
    linarith only [hpU, he]
  have hb : stopBudget l t H :=
    ⟨(hstop hD).1, fun m hm hml => (hstop hD).2 m hm (hml.trans hln)⟩
  have hh : hit t l ≤ slopeLength l t := div_le_self (slopeLength_pos l t).le (by linarith)
  have hl : (l:ℝ)*hit t l ≤ 114688*H :=
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l)).trans (stopBudget_bound hl₀ ht₀ ht₁ hb)
  change (n:ℝ)*p*hit t l ≤ supportGoodBound δ
  unfold supportGoodBound
  apply (le_div_iff₀ hδ).mpr
  calc
    _ = (δ*(n:ℝ))*(p*hit t l) := by ring
    _ ≤ (l:ℝ)*(p*hit t l) := mul_le_mul_of_nonneg_right hdepth (mul_nonneg hp.le (hit_nonneg ht₀ l))
    _ = p*((l:ℝ)*hit t l) := by ring
    _ ≤ p*(114688*H) := mul_le_mul_of_nonneg_left hl hp.le
    _ = 114688*(p*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHp (by norm_num)

private theorem nearSupportMoment_intervalIntegrable (n l : ℕ) {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun t => ((n:ℝ)*tilt t*hit t l)^2) volume (1/2+a) (1/2+2*a) := by
  let u := 1/2+a
  let v := 1/2+2*a
  have hden (t : ℝ) (ht : t ∈ Icc u v) : (1:ℝ)+t ≠ 0 := by
    have hu : (1/2:ℝ)+a ≤ t := ht.1
    linarith
  have hp : ContinuousOn tilt (Icc u v) := by
    unfold tilt
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id) hden
  have hh : ContinuousOn (fun t => hit t l) (Icc u v) :=
    (continuous_slopeLength l).continuousOn.div (continuousOn_const.add continuousOn_id) hden
  exact (((continuousOn_const.mul hp).mul hh).pow 2).intervalIntegrable_of_Icc (by linarith)

/-- The average squared rescaled support is uniformly bounded for polynomially
shrinking shells and depths that are a fixed fraction of the horizon. -/
theorem nearSupportMoment_power_window {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      ∀ l : ℕ, δ*(n:ℝ) ≤ l → l ≤ n →
        IntervalIntegrable (fun t => ((n:ℝ)*tilt t*hit t l)^2) volume (1/2+a) (1/2+2*a) ∧
          (∫ t in (1/2+a)..(1/2+2*a), ((n:ℝ)*tilt t*hit t l)^2) ≤ C*a := by
  obtain ⟨Ctyp, hCtyp, htyp⟩ := nearTypical_power_window hγ 4 (by norm_num)
  obtain ⟨CE,hCE,hError⟩ := delay_error_squared
  let G := supportGoodBound δ
  have hG : 0 < G := by unfold G supportGoodBound supportDelayK; positivity
  let C := G^2 + 4*(1+CE)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hsmall : ∀ᶠ n : ℝ in atTop, n^(-γ) < 1/4 :=
    (tendsto_rpow_neg_atTop hγ).eventually_lt_const (by norm_num)
  have hLog := (isLittleO_log_rpow_atTop hγ).bound (by norm_num : (0:ℝ) < 1)
  have hε : ∀ᶠ n : ℝ in atTop, Ctyp*n^(-γ/2) ≤ 1/2 := by
    have he := ((tendsto_rpow_neg_atTop (show 0 < γ/2 by positivity)).const_mul Ctyp).eventually_lt_const
      (show Ctyp*0 < 1/2 by norm_num)
    filter_upwards [he] with n hn
    simpa only [neg_div] using hn.le
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_natCast_atTop_atTop.eventually htyp,
    tendsto_natCast_atTop_atTop.eventually hsmall, tendsto_natCast_atTop_atTop.eventually hLog,
    tendsto_natCast_atTop_atTop.eventually hε] with n hn htypn hsmalln hLogn hεn
  intro a hlow hhigh l hδn hln
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have ha : 0 < a := (Real.rpow_pos_of_pos hn₀ _).trans_le hlow
  have ha₁ : a ≤ 1/4 := hhigh.trans hsmalln.le
  have hLn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogn : Real.log n ≤ (n:ℝ)^γ := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hLn,
      abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] using hLogn
  have haL : a*Real.log n ≤ 1 := by
    calc
      _ ≤ (n:ℝ)^(-γ)*Real.log n := mul_le_mul_of_nonneg_right hhigh hLn
      _ ≤ (n:ℝ)^(-γ)*(n:ℝ)^γ := mul_le_mul_of_nonneg_left hlogn (Real.rpow_nonneg hn₀.le _)
      _ = _ := by rw [← Real.rpow_add hn₀, neg_add_cancel, Real.rpow_zero]
  let u := 1/2+a
  let v := 1/2+2*a
  let S := Ioc u v
  let μ := volume.restrict S
  have : IsFiniteMeasure μ := by dsimp [μ, S]; infer_instance
  let Q (t : ℝ) := ((n:ℝ)*tilt t*hit t l)^2
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hS : S ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc (by dsimp [u]; linarith) (by dsimp [v]; linarith)
  have hQI : IntervalIntegrable Q volume u v := nearSupportMoment_intervalIntegrable n l ha
  obtain ⟨E, hE, hEint, hEgood⟩ := hError n hn
  have hEs : Integrable E μ := hE.mono_set hS
  have hEgoodS := hEgood.filter_mono (ae_mono (Measure.restrict_mono_set volume hS))
  let B₁ := {t | ¬nearTypicalRatios (Ctyp*(n:ℝ)^(-γ/2)) t}
  let B₂ := {t | 1 ≤ E t}
  let B := toMeasurable μ (B₁ ∪ B₂)
  have hB : MeasurableSet B := measurableSet_toMeasurable μ _
  have hB₁ : μ.real B₁ ≤ a*(n:ℝ)^(-4:ℝ) := htypn a hlow hhigh
  have hB₂ : μ.real B₂ ≤ CE/(n:ℝ)^4 := by
    have hmono : (∫ t, E t ∂μ) ≤ ∫ t in Ioc (1/2:ℝ) 1, E t :=
      setIntegral_mono_set hE (hEgood.mono fun t ht => ht.1) hS.eventuallySubset
    have hm := mul_meas_ge_le_integral_of_nonneg (hEgoodS.mono fun t ht => ht.1) hEs 1
    rw [one_mul] at hm
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)^4)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hm.trans hmono) (by positivity)).trans hEint
  have hBsmall : μ.real B ≤ (1+CE)/(n:ℝ)^2 := by
    unfold B Measure.real
    rw [measure_toMeasurable]
    change μ.real (B₁ ∪ B₂) ≤ _
    calc
      _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
      _ ≤ a*(n:ℝ)^(-4:ℝ) + CE/(n:ℝ)^4 := add_le_add hB₁ hB₂
      _ = (a+CE)/(n:ℝ)^4 := by rw [Real.rpow_neg hn₀.le, Real.rpow_ofNat]; ring
      _ ≤ (1+CE)/(n:ℝ)^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n) (by decide : 2 ≤ 4))
  let U := (2*(n:ℝ)*a)^2
  let R (t : ℝ) := G^2 + B.indicator (fun _ : ℝ => U) t
  have hInd : Integrable (B.indicator (fun _ : ℝ => U)) μ := (integrable_const U).indicator hB
  have hR : Integrable R μ := (integrable_const (G^2)).add hInd
  have hQR : Q ≤ᵐ[μ] R := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S), hEgoodS] with t ht he
    have htI := hS ht
    have ht₀ : 0 ≤ t := by linarith [htI.1]
    have hden : 0 < 1+t := by linarith
    have hp : 0 < tilt t := div_pos (by linarith [htI.1]) hden
    have hp₁ : tilt t ≤ 2*a := by
      unfold tilt
      have htupper : t ≤ 1/2+2*a := ht.2
      exact (div_le_iff₀ hden).mpr (by nlinarith only [htupper, mul_nonneg ha.le ht₀])
    have hQnonneg : 0 ≤ (n:ℝ)*tilt t*hit t l :=
      mul_nonneg (mul_nonneg hn₀.le hp.le) (hit_nonneg ht₀ l)
    by_cases htB : t ∈ B
    · have hQ : (n:ℝ)*tilt t*hit t l ≤ 2*(n:ℝ)*a := by
        calc
          _ ≤ (n:ℝ)*tilt t := mul_le_of_le_one_right (mul_nonneg hn₀.le hp.le) (hit_le_one ht₀ l)
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hp₁ hn₀.le]
      change Q t ≤ R t
      unfold R
      rw [indicator_of_mem htB]
      exact (pow_le_pow_left₀ hQnonneg hQ 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · have htBad : t ∉ B₁ ∪ B₂ := fun hb => htB (subset_toMeasurable μ _ hb)
      have hg : nearTypicalRatios (1/2) t := by
        have hg' : nearTypicalRatios (Ctyp*(n:ℝ)^(-γ/2)) t := by
          by_contra hng
          exact htBad (Or.inl hng)
        exact ⟨hg'.1.trans hεn, fun j => ⟨(hg'.2 j).1.trans hεn, (hg'.2 j).2.trans hεn⟩⟩
      have he₁ : E t ≤ 1 := (lt_of_not_ge fun hut => htBad (Or.inr hut)).le
      have hgB := near_support_good_bound hn hln hδ hδn ht₀ htI.2 haL hp hp₁ hg
        (fun hD => he.2 hD he₁)
      change Q t ≤ R t
      unfold R
      rw [indicator_of_notMem htB, add_zero]
      exact pow_le_pow_left₀ hQnonneg hgB 2
  have hvol : μ.real univ = a := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr huv)]
    dsimp [u,v]
    ring
  refine ⟨hQI,?_⟩
  change (∫ t in u..v, Q t) ≤ C*a
  rw [intervalIntegral.integral_of_le huv]
  calc
    _ ≤ ∫ t, R t ∂μ := integral_mono_ae hQI.1 hR hQR
    _ = a*G^2 + μ.real B * U := by
      unfold R
      rw [integral_add (integrable_const (G^2)) hInd, integral_const, integral_indicator_const _ hB,
        hvol, smul_eq_mul, smul_eq_mul]
    _ ≤ a*G^2 + ((1+CE)/(n:ℝ)^2)*U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hBsmall (sq_nonneg _))
    _ = a*G^2 + 4*(1+CE)*a^2 := by dsimp [U]; field_simp; ring
    _ ≤ C*a := by
      have ha_sq : a^2 ≤ a := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1-a by linarith)]
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left ha_sq (by positivity : 0 ≤ 4*(1+CE))]

end Favard
