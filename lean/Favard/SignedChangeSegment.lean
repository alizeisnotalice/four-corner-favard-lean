import Favard.SignedChangeChart

/-! Angular and spatial substitutions on a pair of explicit pulse segments. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

structure ChangeSegment where
  center : ℝ
  lo : ℝ
  hi : ℝ

def changeWordBand (a e s : ℝ) (I : ChangeSegment) (p : ℝ) : ℝ → ℝ :=
  changeBand (changePosition a e s I.center I.lo p) (changePosition a e s I.center I.hi p)

theorem changeWordBand_range (a e s : ℝ) (I : ChangeSegment) (p y : ℝ) :
    changeWordBand a e s I p y = 0 ∨ changeWordBand a e s I p y = 1 := by
  by_cases hy : y ∈ Ioc (changePosition a e s I.center I.lo p) (changePosition a e s I.center I.hi p) <;>
    simp [changeWordBand,changeBand,hy]

theorem integral_changeWordBand_mul {a e s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (I : ChangeSegment) (hI : I.lo ≤ I.hi) (F : ℝ → ℝ) :
    (∫ y, changeWordBand a e s I p y * F y) =
      s*p * ∫ r in I.lo..I.hi, F (changePosition a e s I.center r p) := by
  have he (r : ℝ) : changePosition a e s I.center r p = (a+e*p+s*I.center)+(s*p)*r := by
    unfold changePosition
    ring
  simp only [changeWordBand,he]
  exact integral_changeBand_affine hI (mul_pos hs hp) F

theorem changeWordBand_ray {a A e E s z c r : ℝ} (J : ChangeSegment)
    (hlo : 0 < changeDenom e E s z r J.lo) (hhi : 0 < changeDenom e E s z r J.hi) (p : ℝ) :
    changeWordBand A E z J p (4*p-changePosition a e s c r p) =
      changeBand (changeChartSlope a A e E s z c J.center r J.lo)
        (changeChartSlope a A e E s z c J.center r J.hi) p := by
  have hm : 4*p-changePosition a e s c r p ∈
      Ioc (changePosition A E z J.center J.lo p) (changePosition A E z J.center J.hi p) ↔
      p ∈ Ioc (changeChartSlope a A e E s z c J.center r J.lo)
        (changeChartSlope a A e E s z c J.center r J.hi) := by
    simp only [mem_Ioc,changeChartSlope,div_lt_iff₀ hlo,le_div_iff₀ hhi]
    unfold changePosition changeDenom
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  simp only [changeWordBand,changeBand,Set.indicator,hm]

theorem integral_ray_chart {a A e E s z c r u v : ℝ} (J : ChangeSegment) (hJ : J.lo ≤ J.hi)
    (hD : ∀ R ∈ Icc J.lo J.hi, 0 < changeDenom e E s z r R)
    (hB : 0 ≤ a+A+s*c+z*J.center) (hz : 0 ≤ z) (g : ℝ → ℝ) :
    (∫ p in Ioc u v, s*p*g p*changeWordBand A E z J p (4*p-changePosition a e s c r p)) =
      ∫ R in J.lo..J.hi, s*z*(changeChartSlope a A e E s z c J.center r R)^2 /
        changeDenom e E s z r R * (Ioc u v).indicator g (changeChartSlope a A e E s z c J.center r R) := by
  let P := changeChartSlope a A e E s z c J.center r
  have hlo := hD J.lo ⟨le_rfl,hJ⟩
  have hhi := hD J.hi ⟨hJ,le_rfl⟩
  have hP : P J.lo ≤ P J.hi := by
    apply div_le_div_of_nonneg_left hB hhi
    unfold changeDenom
    linarith only [mul_le_mul_of_nonneg_left hJ hz]
  have he (p : ℝ) : (Ioc u v).indicator (fun p => s*p*g p*
      changeWordBand A E z J p (4*p-changePosition a e s c r p)) p =
      (Ioc (P J.lo) (P J.hi)).indicator (fun p => s*p*(Ioc u v).indicator g p) p := by
    have H := changeWordBand_ray (a := a) (A := A) (c := c) J hlo hhi p
    change changeWordBand A E z J p _ = changeBand (P J.lo) (P J.hi) p at H
    by_cases h₁ : p ∈ Ioc u v <;> by_cases h₂ : p ∈ Ioc (P J.lo) (P J.hi) <;>
      simp [h₁,h₂,H,changeBand]
  calc
    _ = ∫ p in Ioc (P J.lo) (P J.hi), s*p*(Ioc u v).indicator g p := by
      rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall he)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hP]
      exact integral_changeChartSlope hJ hD hB hz _

/-- Exact chart on a coarse/fine segment pair, with the angular restriction
inside the chart. Both substitutions preserve the specified finite measures. -/
theorem integral_changeWordBand_pair {a A e E s z u v : ℝ} (I J : ChangeSegment)
    (hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi) (hu : 0 < u) (huv : u ≤ v)
    (hs : 0 < s) (hz : 0 ≤ z)
    (hD : ∀ r ∈ Icc I.lo I.hi, ∀ R ∈ Icc J.lo J.hi, 0 < changeDenom e E s z r R)
    (hB : 0 ≤ a+A+s*I.center+z*J.center) {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    (∫ p in Ioc u v, g p * ∫ y, changeWordBand a e s I p y * changeWordBand A E z J p (4*p-y)) =
      ∫ r in I.lo..I.hi, ∫ R in J.lo..J.hi,
        s*z*(changeChartSlope a A e E s z I.center J.center r R)^2 / changeDenom e E s z r R *
          (Ioc u v).indicator g (changeChartSlope a A e E s z I.center J.center r R) := by
  let f := fun (p r : ℝ) => s*p*g p*changeWordBand A E z J p (4*p-changePosition a e s I.center r p)
  let μ := volume.restrict (Ioc u v)
  let ν := volume.restrict (Ioc I.lo I.hi)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm : Measurable (Function.uncurry f) := by
    let S := {w : ℝ × ℝ | 4*w.1-changePosition a e s I.center w.2 w.1 ∈
      Ioc (changePosition A E z J.center J.lo w.1) (changePosition A E z J.center J.hi w.1)}
    let L := fun w : ℝ × ℝ => changePosition A E z J.center J.lo w.1
    let U := fun w : ℝ × ℝ => changePosition A E z J.center J.hi w.1
    let X := fun w : ℝ × ℝ => 4*w.1-changePosition a e s I.center w.2 w.1
    have hL : Measurable L := by unfold L changePosition; fun_prop
    have hU : Measurable U := by unfold U changePosition; fun_prop
    have hX : Measurable X := by unfold X changePosition; fun_prop
    have hS : MeasurableSet S := by
      change MeasurableSet ({w : ℝ × ℝ | L w < X w} ∩ {w : ℝ × ℝ | X w ≤ U w})
      exact (measurableSet_lt hL hX).inter (measurableSet_le hX hU)
    exact ((measurable_const.mul measurable_fst).mul (hg.comp measurable_fst)).mul
      (measurable_const.indicator hS)
  have hb (p r : ℝ) (h : p ∈ Ioc u v) : ‖f p r‖ ≤ s*v := by
    rcases changeWordBand_range A E z J p (4*p-changePosition a e s I.center r p) with hc|hc
    · simp [f,hc,mul_nonneg hs.le (hu.le.trans huv)]
    · unfold f
      rw [hc,mul_one,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (hu.le.trans h.1.le)]
      exact (mul_le_of_le_one_right (mul_nonneg hs.le (hu.le.trans h.1.le)) (hgI _ h)).trans
        (mul_le_mul_of_nonneg_left h.2 hs.le)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_const (μ := μ.prod ν) (s*v)).mono' hm.aestronglyMeasurable
    have ha : ∀ᵐ w : ℝ × ℝ ∂μ.prod ν, w.1 ∈ Ioc u v :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually
        (p := fun y : ℝ => y ∈ Ioc u v) (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with w hw
    exact hb _ _ hw
  calc
    _ = ∫ p in Ioc u v, ∫ r in Ioc I.lo I.hi, f p r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro p hp
      change g p*(∫ y, changeWordBand a e s I p y * changeWordBand A E z J p (4*p-y)) =
        ∫ r in Ioc I.lo I.hi, f p r
      rw [integral_changeWordBand_mul hs (hu.trans hp.1) I hI,intervalIntegral.integral_of_le hI]
      change _ = ∫ r in Ioc I.lo I.hi, (s*p*g p)*_
      rw [integral_const_mul]
      ring
    _ = ∫ r in Ioc I.lo I.hi, ∫ p in Ioc u v, f p r := integral_integral_swap hi
    _ = _ := by
      rw [intervalIntegral.integral_of_le hI]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact integral_ray_chart J hJ (hD r (Ioc_subset_Icc_self hr)) hB hz g

end Favard
