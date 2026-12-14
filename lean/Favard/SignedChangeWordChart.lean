import Favard.SignedChangeWords
import Favard.SignedChangeSumWindow

/-! Segment charts for labelled word pairs and their frozen counterparts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 900000

def pulseSegment : Fin 3 → ChangeSegment :=
  ![⟨1/2, -1/2, 1/2⟩, ⟨1/4, 0, 1/2⟩, ⟨3/4, -1/2, 0⟩]

def pulseSign (j : Fin 3) : ℝ := if j = 0 then 1 else -1

theorem pulseSegment_order (j : Fin 3) : (pulseSegment j).lo ≤ (pulseSegment j).hi := by
  fin_cases j <;> norm_num [pulseSegment]

theorem pulseSegment_center (j : Fin 3) : (pulseSegment j).center ∈ Icc (1/4:ℝ) 1 := by
  fin_cases j <;> norm_num [pulseSegment]

theorem pulseSegment_radius {j : Fin 3} {r : ℝ} (hr : r ∈ Icc (pulseSegment j).lo (pulseSegment j).hi) :
    |r| ≤ 1/2 := by
  rw [abs_le]
  fin_cases j <;> norm_num [pulseSegment] at hr <;> constructor <;> linarith [hr.1,hr.2]

theorem pulseSign_abs (j : Fin 3) : |pulseSign j| = 1 := by
  unfold pulseSign; split <;> norm_num

theorem pulseSegment_length_sum : ∑ j : Fin 3, ((pulseSegment j).hi-(pulseSegment j).lo) = 2 := by
  norm_num [Fin.sum_univ_succ, pulseSegment]

theorem pulseSegment_signed_length : ∑ j : Fin 3, pulseSign j*((pulseSegment j).hi-(pulseSegment j).lo) = 0 := by
  norm_num [Fin.sum_univ_succ, pulseSegment, pulseSign]

theorem changeScale_mem (k : ℕ) : changeScale k ∈ Icc (0:ℝ) 1 :=
  ⟨(changeScale_pos _).le,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩

theorem changeMesh_nonneg (k i : ℕ) : 0 ≤ changeMesh k i := by unfold changeMesh; positivity

theorem prefixStart_signedSlope {k i : ℕ} (hi : i < 4^k) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/4)) :
    prefixStart k i (signedSlope p) = changeMesh k i + prefixCoeff k i*p := by
  have H := signedSlope_spec hp.1 hp.2
  rw [prefixStart_eq_tileStart k i hi (by linarith only [H.1]), tileStart, H.2.2]
  simp [changeMesh]

private theorem pulse_affine_indicator {k i : ℕ} (hi : i < 4^k) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/4))
    (y u v : ℝ) :
    changeBand u v ((4:ℝ)^k*(y-prefixStart k i (signedSlope p))) =
      changeBand (changeMesh k i + prefixCoeff k i*p + changeScale k*u)
        (changeMesh k i + prefixCoeff k i*p + changeScale k*v) y := by
  have hM : 0 < (4:ℝ)^k := by positivity
  have h (a : ℝ) : a/(4:ℝ)^k = changeScale k*a := by
    unfold changeScale; field_simp
  have he : (4:ℝ)^k*(y-prefixStart k i (signedSlope p)) ∈ Ioc u v ↔
      y ∈ Ioc (changeMesh k i + prefixCoeff k i*p + changeScale k*u)
        (changeMesh k i + prefixCoeff k i*p + changeScale k*v) := by
    rw [prefixStart_signedSlope hi hp]
    simp only [mem_Ioc, ← div_lt_iff₀' hM, ← le_div_iff₀' hM, h]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]
  simp only [changeBand, Set.indicator,he]

private theorem changeWord_ae_bands {k i : ℕ} (hi : i < 4^k) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/4)) :
    changeWord k i p =ᵐ[volume] fun y =>
      ∑ j : Fin 3, pulseSign j * changeWordBand (changeMesh k i) (prefixCoeff k i) (changeScale k) (pulseSegment j) p y := by
  have hs := signedSlope_spec hp.1 hp.2
  let f := fun y => (4:ℝ)^k * (y-prefixStart k i (signedSlope p))
  have hm : QuasiMeasurePreserving f volume volume :=
    (Measure.quasiMeasurePreserving_smul (E := ℝ) (volume : Measure ℝ) (by positivity : (4:ℝ)^k ≠ 0)).comp
      (measurePreserving_sub_right volume _).quasiMeasurePreserving
  filter_upwards [hm.ae (signedChange_zero_pulses hs.1)] with y hy
  change changeWord k i p y = _
  unfold changeWord
  change signedChange 0 (signedSlope p) (f y) = _
  have hy' : signedChange 0 (signedSlope p) (f y) =
      birthPulse (tilt (signedSlope p)) (f y) - deathPulse (tilt (signedSlope p)) (f y) := hy
  rw [hy', hs.2.2]
  simp only [birthPulse, deathPulse, f, pulse_affine_indicator hi hp]
  let band := changeWordBand (changeMesh k i) (prefixCoeff k i) (changeScale k)
  let a := changeMesh k i + prefixCoeff k i*p
  let s := changeScale k
  have h₀ : band (pulseSegment 0) p y = changeBand (a+s*(1/2-p/2)) (a+s*(1/2+p/2)) y := by
    simp only [band,a,s,pulseSegment,Matrix.cons_val_zero,changeWordBand,changePosition]
    congr 1 <;> ring
  have h₁ : band (pulseSegment 1) p y = changeBand (a+s*(1/4)) (a+s*(1/4+p/2)) y := by
    simp only [band,a,s,pulseSegment,changeWordBand,changePosition]
    norm_num <;> (congr 1 <;> ring)
  have h₂ : band (pulseSegment 2) p y = changeBand (a+s*(3/4-p/2)) (a+s*(3/4)) y := by
    simp only [band,a,s,pulseSegment,changeWordBand,changePosition]
    norm_num <;> (congr 1 <;> ring)
  change changeBand _ _ y - (changeBand _ _ y + changeBand _ _ y) =
    ∑ j : Fin 3, pulseSign j * band (pulseSegment j) p y
  rw [Fin.sum_univ_three,h₀,h₁,h₂]
  norm_num [pulseSign,a,s] <;> ring

private def wordBand (k i : ℕ) (j : Fin 3) (p : ℝ) : ℝ → ℝ :=
  changeWordBand (changeMesh k i) (prefixCoeff k i) (changeScale k) (pulseSegment j) p

private theorem integrable_wordBand_pair (l m i j : ℕ) (J K : Fin 3) (p : ℝ) :
    Integrable (fun y => wordBand l i J p y * wordBand m j K p (4*p-y)) := by
  have hb (k i : ℕ) (J : Fin 3) : Integrable (wordBand k i J p) := integrable_changeBand _ _
  exact (hb l i J).mul_bdd ((hb m j K).comp_sub_left _).aestronglyMeasurable (Eventually.of_forall fun y => by
    rcases changeWordBand_range (changeMesh m j) (prefixCoeff m j) (changeScale m) (pulseSegment K) p (4*p-y) with h|h <;>
      exact show ‖wordBand m j K p (4*p-y)‖ ≤ 1 from by simp [wordBand,h])

private theorem wordBand_nonnegative_support {k i : ℕ} (hi : i < 4^k) (J : Fin 3) {p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (1/4)) {y : ℝ} (hy : y < 0) : wordBand k i J p y = 0 := by
  have hs := signedSlope_spec hp.1 hp.2
  have hx := (hasTiles_prefixCoeff k).2.1 i hi _ hs.1 hs.2.1
  rw [← prefixStart_eq_tileStart k i hi (by linarith only [hs.1]), prefixStart_signedSlope hi hp] at hx
  have hr := (abs_le.mp (pulseSegment_radius (j:=J) (r:=(pulseSegment J).lo)
    ⟨le_rfl,pulseSegment_order J⟩)).1
  have hc := (pulseSegment_center J).1
  have h := mul_le_mul_of_nonneg_left hr hp.1
  have hc' : 0 ≤ (pulseSegment J).center + p*(pulseSegment J).lo := by linarith only [hc,h,hp.2]
  have h' : 0 ≤ changePosition (changeMesh k i) (prefixCoeff k i) (changeScale k)
      (pulseSegment J).center (pulseSegment J).lo p :=
    add_nonneg hx (mul_nonneg (changeScale_pos k).le hc')
  unfold wordBand changeWordBand changeBand
  apply indicator_of_notMem
  intro hy'
  exact hy.not_ge (h'.trans hy'.1.le)

private theorem integral_wordPair_eq_bands {l m i j : ℕ} (hi : i < 4^l) (hj : j < 4^m)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/4)) :
    changeWordPair l m i j p = ∑ J : Fin 3, ∑ K : Fin 3, (pulseSign J*pulseSign K) *
      ∫ y, wordBand l i J p y * wordBand m j K p (4*p-y) := by
  have h := changeWord_ae_bands hi hp
  have h' := ((volume : Measure ℝ).measurePreserving_sub_left (4*p)).quasiMeasurePreserving.ae (changeWord_ae_bands hj hp)
  unfold changeWordPair
  calc
    _ = ∫ y in Icc 0 (4*p), ∑ J : Fin 3, ∑ K : Fin 3,
        (pulseSign J*pulseSign K)*(wordBand l i J p y * wordBand m j K p (4*p-y)) := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [h,h'] with y hy hy'
      have hy' : changeWord m j p (4*p-y) = _ := hy'
      rw [hy,hy',Finset.sum_mul]
      simp only [Finset.mul_sum,wordBand]
      congr 1
      ext J
      apply Finset.sum_congr rfl
      intro K _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun J _ => integrable_finsetSum _ (fun K _ =>
        ((integrable_wordBand_pair l m i j J K p).const_mul _).integrableOn))]
      simp_rw [integral_finsetSum _ (fun K _ =>
        ((integrable_wordBand_pair l m i j _ K p).const_mul _).integrableOn),integral_const_mul]
      congr 1
      ext J
      apply Finset.sum_congr rfl
      intro K _
      congr 1
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ Icc 0 (4*p)
      · simp [hy]
      · rw [mem_Icc,not_and_or] at hy
        rcases hy with hy|hy
        · have hy := lt_of_not_ge hy
          rw [indicator_of_notMem (fun h : y ∈ Icc 0 (4*p) => hy.not_ge h.1)]
          change 0 = wordBand l i J p y * wordBand m j K p (4*p-y)
          rw [wordBand_nonnegative_support hi J hp hy,zero_mul]
        · have hy := lt_of_not_ge hy
          rw [indicator_of_notMem (fun h : y ∈ Icc 0 (4*p) => (not_le_of_gt hy) h.2)]
          change 0 = wordBand l i J p y * wordBand m j K p (4*p-y)
          rw [wordBand_nonnegative_support hj K hp (sub_neg.mpr hy),mul_zero]

private theorem measurable_wordBand (k i : ℕ) (J : Fin 3) :
    Measurable (fun w : ℝ × ℝ => wordBand k i J w.1 w.2) := by
  let L := fun w : ℝ × ℝ => changePosition (changeMesh k i) (prefixCoeff k i) (changeScale k)
    (pulseSegment J).center (pulseSegment J).lo w.1
  let R := fun w : ℝ × ℝ => changePosition (changeMesh k i) (prefixCoeff k i) (changeScale k)
    (pulseSegment J).center (pulseSegment J).hi w.1
  let S := {w : ℝ × ℝ | L w < w.2} ∩ {w : ℝ × ℝ | w.2 ≤ R w}
  have hL : Measurable L := by unfold L changePosition; fun_prop
  have hR : Measurable R := by unfold R changePosition; fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_lt hL measurable_snd).inter (measurableSet_le measurable_snd hR)
  change Measurable (S.indicator (fun _ => (1:ℝ)))
  exact measurable_const.indicator hS

theorem integral_changeWordPair_chart {l m i j : ℕ} (hi : i < 4^l) (hj : j < 4^m)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1/4) {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    (∫ p in Ioc u v, g p*changeWordPair l m i j p) =
      ∑ J : Fin 3, ∑ K : Fin 3, (pulseSign J*pulseSign K) *
        ∫ r in (pulseSegment J).lo..(pulseSegment J).hi, ∫ R in (pulseSegment K).lo..(pulseSegment K).hi,
          changeSumTerm l m i j u v g (pulseSegment J).center r (pulseSegment K).center R := by
  let f := fun J K p => g p * ∫ y, wordBand l i J p y * wordBand m j K p (4*p-y)
  have hf (J K : Fin 3) : IntegrableOn (f J K) (Ioc u v) := by
    let H := fun w : ℝ × ℝ => (w.1,4*w.1-w.2)
    have hH : Measurable H := measurable_fst.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd)
    have hcomp : Measurable ((fun w : ℝ × ℝ => wordBand m j K w.1 w.2) ∘ H) :=
      (measurable_wordBand m j K).comp hH
    have hproduct : Measurable (fun w : ℝ × ℝ => wordBand l i J w.1 w.2 * wordBand m j K w.1 (4*w.1-w.2)) :=
      (measurable_wordBand l i J).mul hcomp
    have hm : Measurable (f J K) :=
      hg.mul (hproduct.stronglyMeasurable.integral_prod_right' (ν:= volume)).measurable
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    change ‖g p * (∫ y, wordBand l i J p y * wordBand m j K p (4*p-y))‖ ≤ 1
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hgI _ hp)).trans ?_
    have hp' : p ∈ Icc (0:ℝ) (1/4) := ⟨hu.le.trans hp.1.le,hp.2.trans hv⟩
    have he : (∫ y, wordBand l i J p y * wordBand m j K p (4*p-y)) =
        ∫ y in Icc 0 (4*p), wordBand l i J p y * wordBand m j K p (4*p-y) := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ Icc 0 (4*p)
      · simp [hy]
      · rw [mem_Icc,not_and_or] at hy
        rcases hy with hy|hy
        · have hy := lt_of_not_ge hy
          rw [indicator_of_notMem (fun h : y ∈ Icc 0 (4*p) => hy.not_ge h.1)]
          change wordBand l i J p y * wordBand m j K p (4*p-y) = 0
          rw [wordBand_nonnegative_support hi J hp' hy,zero_mul]
        · have hy := lt_of_not_ge hy
          rw [indicator_of_notMem (fun h : y ∈ Icc 0 (4*p) => (not_le_of_gt hy) h.2)]
          change wordBand l i J p y * wordBand m j K p (4*p-y) = 0
          rw [wordBand_nonnegative_support hj K hp' (sub_neg.mpr hy),mul_zero]
    rw [he]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ _y in Icc 0 (4*p), (1:ℝ) := by
        apply setIntegral_mono_on (integrable_wordBand_pair l m i j J K p).abs.integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        intro y hy
        rcases changeWordBand_range (changeMesh l i) (prefixCoeff l i) (changeScale l) (pulseSegment J) p y with h|h <;>
          rcases changeWordBand_range (changeMesh m j) (prefixCoeff m j) (changeScale m) (pulseSegment K) p (4*p-y) with h'|h' <;>
            simp [wordBand,h,h']
      _ ≤ _ := by
        rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith only [hp'.1]),smul_eq_mul]
        linarith only [hp'.2]
  calc
    _ = ∫ p in Ioc u v, ∑ J : Fin 3, ∑ K : Fin 3, (pulseSign J*pulseSign K) * f J K p := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro p hp
      change g p*changeWordPair l m i j p = _
      rw [integral_wordPair_eq_bands hi hj ⟨hu.le.trans hp.1.le,hp.2.trans hv⟩]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      unfold f
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun J _ => integrable_finsetSum _ (fun K _ => (hf J K).const_mul _))]
      simp_rw [integral_finsetSum _ (fun K _ => (hf _ K).const_mul _),integral_const_mul]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro K _
      congr 1
      exact integral_changeWordBand_pair (pulseSegment J) (pulseSegment K) (pulseSegment_order _) (pulseSegment_order _)
        hu huv (changeScale_pos _)
        (changeScale_pos _).le (fun r hr R hR => (show (0:ℝ) < 5/3 by norm_num).trans_le <|
          changeDenom_lower (prefixCoeff_two_thirds _ _) (prefixCoeff_two_thirds _ _) (changeScale_mem _)
            (changeScale_mem _) (pulseSegment_radius hr) (pulseSegment_radius hR))
        (by have := changeMesh_nonneg l i; have := changeMesh_nonneg m j
            have := (pulseSegment_center J).1; have := (pulseSegment_center K).1
            have := (changeScale_pos l).le; have := (changeScale_pos m).le; positivity) hg hgI

end Favard
