import Favard.SignedTripleActive
import Favard.SignedTripleTests
import Favard.SignedSpectrumFreeze

/-! The article's weighted spatial integral before and after freezing the
actual residual chart, with an explicit bound per choice of the tails. -/
noncomputable section
open Set MeasureTheory
namespace Favard.TripleGeometry

private theorem abs_product_change (a b c a' b' c' : ℝ)
    (ha' : |a'| ≤ 3) (hb : |b| ≤ 3) (hb' : |b'| ≤ 3) (hc : |c| ≤ 3) :
    |a*b*c-a'*b'*c'| ≤ 9*(|a-a'|+|b-b'|+|c-c'|) := by
  rw [show a*b*c-a'*b'*c' = ((a-a')*b*c + a'*(b-b')*c) + a'*b'*(c-c') by ring]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [abs_mul]
  have h₁ : |a-a'| * |b| * |c| ≤ |a-a'| * 3*3 := by gcongr
  have h₂ : |a'| * |b-b'| * |c| ≤ 3*|b-b'| * 3 := by gcongr
  have h₃ : |a'| * |b'| * |c-c'| ≤ 3*3*|c-c'| := by gcongr
  linarith only [h₁,h₂,h₃]

private theorem abs_product_le (a b c : ℝ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : |c| ≤ 3) :
    |a*b*c| ≤ 27 := by
  simp only [abs_mul]
  exact (show |a| * |b| * |c| ≤ 3*3*3 by gcongr).trans_eq (by norm_num)

private theorem measurable_residual {α : Type*} [MeasurableSpace α] (e : Bool)
    {p x : α → ℝ} (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun v => signedResidualPulse e (p v) (x v)) := by
  have h (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun v => changeBand (a v) (b v) (x v)) := by
    change Measurable (({v | a v < x v} ∩ {v | x v ≤ b v}).indicator (fun _ => (1:ℝ)))
    exact measurable_const.indicator ((measurableSet_lt ha hx).inter (measurableSet_le hx hb))
  have h₁ := h (fun v => 1/2-p v/2) (fun v => 1/2+p v/2) (by fun_prop) (by fun_prop)
  have h₂ := h (fun _ => 1/4) (fun v => 1/4+p v/2) (by fun_prop) (by fun_prop)
  have h₃ := h (fun v => 3/4-p v/2) (fun _ => 3/4) (by fun_prop) (by fun_prop)
  cases e
  · exact h₁.sub (h₂.add h₃)
  · exact h₁.add (h₂.add h₃)

private theorem integrable_pulseEdges (ρ p : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun v => signedPulseEdges ρ p (f v)) signedUnitSquare := by
  have hi (a : ℝ) : Integrable (fun v => signedEdge ρ a (f v)) signedUnitSquare := by
    apply Integrable.of_bound ((measurable_const.indicator measurableSet_Icc).comp hf).aestronglyMeasurable 1
    exact ae_of_all _ fun v => by by_cases h : f v ∈ Icc (a-ρ) (a+ρ) <;> simp [signedEdge,h]
  exact (((hi _).add (hi _)).add ((hi _).add (hi _))).add ((hi _).add (hi _))

private theorem pulseEdges_second {ρ : ℝ} (hρ : 0 ≤ ρ) (p : ℝ) :
    (∫ v : ℝ × ℝ, signedPulseEdges ρ p v.2 ∂signedUnitSquare) ≤ 24*ρ := by
  have h := signedPulseEdges_square_affine hρ (a := 1) (by norm_num) 0 0 p
  simp only [one_mul,zero_mul,add_zero] at h
  have hs := integral_prod_swap (μ:=signedUnitMeasure) (ν:=signedUnitMeasure)
    (fun v : ℝ × ℝ => signedPulseEdges ρ p v.1)
  simpa only [signedUnitSquare,Prod.fst_swap] using hs.trans_le h

private theorem ae_signedUnitSquare :
    ∀ᵐ v ∂signedUnitSquare, v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  unfold signedUnitSquare signedUnitMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem chart_weight_change {A B S R d M L : ℝ} (hS : 4 ≤ S) (hR : 4 ≤ R)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hB : |B| ≤ M) (hAB : |A-B| ≤ 2*L*d) (hSR : |S-R| ≤ 2*d) :
    |A/S-B/R| ≤ (L/2+M/8)*d := by
  have hs : 0 < S := by linarith only [hS]
  have hr : 0 < R := by linarith only [hR]
  have hSR₀ : (16:ℝ) ≤ S*R := by nlinarith only [hS,hR,mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hR)]
  have h₁ : |(A-B)/S| ≤ (L/2)*d := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact hAB.trans (by nlinarith only [mul_le_mul_of_nonneg_left hS (show 0 ≤ L*d/2 by positivity)])
  have h₂ : |B*(R-S)/(S*R)| ≤ M/8*d := by
    rw [abs_div,abs_mul,abs_sub_comm R S,abs_of_pos (mul_pos hs hr),div_le_iff₀ (mul_pos hs hr)]
    refine (mul_le_mul hB hSR (abs_nonneg _) hM).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hSR₀ (show 0 ≤ M/8*d by positivity)]
  rw [show A/S-B/R = (A-B)/S+B*(R-S)/(S*R) by field_simp [hs.ne',hr.ne']; ring]
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

set_option maxHeartbeats 3000000 in
/-- Freezing error on the unit square for one choice of all the remaining
digits. The hypotheses on the angular majorant hold with M ≲ a⁻¹ and
L ≲ a⁻². The scaling outside the integral is T/d where T=d/q. -/
theorem signedChartFreeze_integral {g q d M L : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/4) (hq : 0 < q) (hqd : q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) {x y : Axis} {tx ty : Tail}
    (hx : x.Admissible g) (hy : y.Admissible g) (htx : tx.Unit) (hty : ty.Unit)
    (hx' : (x.append d tx).Admissible g) (hy' : (y.append d ty).Admissible g)
    {w : ℝ → ℝ} (hw : Continuous w) (hwM : ∀ z, |w z| ≤ M)
    (hwL : ∀ z u, |w z-w u| ≤ L*|z-u|) (e₁ e₂ e₃ : Bool) :
    |(∫ v, signedChartTest g q (x.append d tx) (y.append d ty) w e₁ e₂ e₃ v ∂signedUnitSquare) -
      (∫ v, signedChartFrozenTest g q d x y tx ty w e₁ e₂ e₃ v ∂signedUnitSquare)| ≤
      27*(L/2+M/8)*d + 2592*M*d*(d/q) := by
  let X := x.append d tx
  let Y := y.append d ty
  let z := zZero g x y
  let P := chartPulseParameter z
  let ρ := 8*d*(d/q)
  let F := signedChartTest g q X Y w e₁ e₂ e₃
  let G := signedChartFrozenTest g q d x y tx ty w e₁ e₂ e₃
  let E₁ := fun v : ℝ × ℝ => signedPulseEdges (2*ρ) P v.1
  let E₂ := fun v : ℝ × ℝ => signedPulseEdges (2*ρ) P (frozenMiddle g q d x y tx ty v)
  let E₃ := fun v : ℝ × ℝ => signedPulseEdges (2*ρ) P v.2
  have hd : 0 ≤ d := hq.le.trans hqd
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hT : 1 ≤ d/q := (le_div_iff₀ hq).2 (by simpa using hqd)
  have hs := (parameter_bounds hg hg' hx hy).1.1
  have hs' := (parameter_bounds hg hg' hx' hy').1.1
  have hminor (v : ℝ) {A : ℝ} (hA : 4 ≤ A) : |w v/A| ≤ M/4 := by
    have ha : 0 < A := by linarith only [hA]
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
    exact (hwM v).trans (by nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ M/4 by positivity)])
  have hpBound (p v₁ v₂ v₃ : ℝ) : |chartPulseProduct e₁ e₂ e₃ p v₁ v₂ v₃| ≤ 27 :=
    abs_product_le _ _ _ (signedResidualPulse_bound _ _ _) (signedResidualPulse_bound _ _ _)
      (signedResidualPulse_bound _ _ _)
  have hF : Integrable F signedUnitSquare := by
    have hza : Measurable (angle g q X Y) := by unfold angle; fun_prop
    have hpa : Measurable (fun v => chartPulseParameter (angle g q X Y v)) := by
      unfold chartPulseParameter; fun_prop
    have hma : Measurable (middle g q X Y) := by unfold middle; fun_prop
    apply Integrable.of_bound (((hw.measurable.comp hza).div measurable_const).mul
      (((measurable_residual e₁ hpa measurable_fst).mul (measurable_residual e₂ hpa hma)).mul
        (measurable_residual e₃ hpa measurable_snd))).aestronglyMeasurable (M/4*27)
    exact ae_of_all _ fun v => by
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      exact mul_le_mul (hminor _ hs') (hpBound _ _ _ _) (abs_nonneg _) (by positivity)
  have hG : Integrable G signedUnitSquare := by
    have hma : Measurable (frozenMiddle g q d x y tx ty) := by unfold frozenMiddle middle; fun_prop
    apply Integrable.of_bound (measurable_const.mul
      (((measurable_residual e₁ measurable_const measurable_fst).mul
        (measurable_residual e₂ measurable_const hma)).mul
        (measurable_residual e₃ measurable_const measurable_snd))).aestronglyMeasurable (M/4*27)
    exact ae_of_all _ fun v => by
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      exact mul_le_mul (hminor _ hs) (hpBound _ _ _ _) (abs_nonneg _) (by positivity)
  have hma : Measurable (frozenMiddle g q d x y tx ty) := by unfold frozenMiddle middle; fun_prop
  have hE₁ : Integrable E₁ signedUnitSquare := integrable_pulseEdges (2*ρ) P measurable_fst
  have hE₂ : Integrable E₂ signedUnitSquare := integrable_pulseEdges (2*ρ) P hma
  have hE₃ : Integrable E₃ signedUnitSquare := integrable_pulseEdges (2*ρ) P measurable_snd
  have hρ₂ : 0 ≤ 2*ρ := mul_nonneg (by norm_num) hρ
  have hstrip₁ : (∫ v, E₁ v ∂signedUnitSquare) ≤ 48*ρ := by
    simpa only [E₁,one_mul,zero_mul,add_zero,show (24:ℝ)*(2*ρ)=48*ρ by ring] using
      signedPulseEdges_square_affine hρ₂ (a:=1) (by norm_num) 0 0 P
  have hstrip₂ : (∫ v, E₂ v ∂signedUnitSquare) ≤ 48*ρ := by
    have hα := (parameter_bounds hg hg' hx hy).2.2.2.2
    have hAff (v : ℝ × ℝ) : frozenMiddle g q d x y tx ty v =
        (1-g*r g x y)*v.1 + (g*r g x y)*v.2 +
        (-(H g x y/q)-d/q*firstVariation g x y tx ty) := by
      unfold frozenMiddle middle
      ring
    simp only [E₂,hAff]
    convert signedPulseEdges_square_affine hρ₂ (a:=1-g*r g x y)
      (by linarith only [hα]) (g*r g x y) (-(H g x y/q)-d/q*firstVariation g x y tx ty) P using 1
    ring
  have hstrip₃ : (∫ v, E₃ v ∂signedUnitSquare) ≤ 48*ρ := by
    simpa only [E₃,show (24:ℝ)*(2*ρ)=48*ρ by ring] using
      pulseEdges_second hρ₂ P
  let K := 27*(L/2+M/8)*d
  let A := (9:ℝ)*M/4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdom :
      ∀ᵐ v ∂signedUnitSquare, |F v-G v| ≤ K+A*(E₁ v+E₂ v+E₃ v) := by
    filter_upwards [ae_signedUnitSquare] with v hv
    obtain ⟨hz,hp,hmid⟩ := chartFreeze_differences hg hg' hq hqd hx hy htx hty hx' hy' hv
    let p := chartPulseParameter (angle g q X Y v)
    let m := middle g q X Y v
    let m' := frozenMiddle g q d x y tx ty v
    have hp' : |p-P| ≤ 2*ρ := by
      change |p-P| ≤ _ at hp
      have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ 16*d by positivity)
      dsimp only [ρ]
      nlinarith only [hp,h,hd]
    have hj₁ := signedResidualPulse_change e₁ hp' (show |v.1-v.1| ≤ ρ by simpa)
    have hj₂ := signedResidualPulse_change e₂ hp' (show |m-m'| ≤ ρ from hmid)
    have hj₃ := signedResidualPulse_change e₃ hp' (show |v.2-v.2| ≤ ρ by simpa)
    have hprod : |chartPulseProduct e₁ e₂ e₃ p v.1 m v.2-chartPulseProduct e₁ e₂ e₃ P v.1 m' v.2|
        ≤ 9*(E₁ v+E₂ v+E₃ v) := by
      exact (abs_product_change _ _ _ _ _ _ (signedResidualPulse_bound _ _ _)
        (signedResidualPulse_bound _ _ _) (signedResidualPulse_bound _ _ _)
        (signedResidualPulse_bound _ _ _)).trans (by dsimp only [E₁,E₂,E₃]; linarith only [hj₁,hj₂,hj₃])
    have hD := (uniform_linearization hg hg' hd x y tx ty hx hy htx hty hx' hy').2.2.2.2
    have hW := chart_weight_change hs' hs hd hM hL (hwM z)
      ((hwL _ _).trans ((mul_le_mul_of_nonneg_left hz hL).trans_eq (by ring))) hD
    let A₁ := w (angle g q X Y v)/S g X Y
    let A₀ := w z/S g x y
    let C₁ := chartPulseProduct e₁ e₂ e₃ p v.1 m v.2
    let C₀ := chartPulseProduct e₁ e₂ e₃ P v.1 m' v.2
    change |A₁*C₁-A₀*C₀| ≤ _
    rw [show A₁*C₁-A₀*C₀=(A₁-A₀)*C₁+A₀*(C₁-C₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have he : 0 ≤ 9*(E₁ v+E₂ v+E₃ v) := (abs_nonneg _).trans hprod
    calc
      _ ≤ ((L/2+M/8)*d)*27 + (M/4)*(9*(E₁ v+E₂ v+E₃ v)) :=
        add_le_add (mul_le_mul hW (hpBound _ _ _ _) (abs_nonneg _) (by positivity))
          (mul_le_mul (hminor _ hs) hprod (abs_nonneg _) (by positivity))
      _ = _ := by dsimp only [K,A]; ring
  change |(∫ v, F v ∂signedUnitSquare) - (∫ v, G v ∂signedUnitSquare)| ≤ _
  rw [← integral_sub hF hG]
  refine (abs_integral_le_integral_abs).trans ?_
  have hE : Integrable (E₁+E₂+E₃) signedUnitSquare := (hE₁.add hE₂).add hE₃
  have hadd {F₀ G₀ : ℝ × ℝ → ℝ} (hF₀ : Integrable F₀ signedUnitSquare) (hG₀ : Integrable G₀ signedUnitSquare) :
      (∫ v, (F₀+G₀) v ∂signedUnitSquare) =
        (∫ v, F₀ v ∂signedUnitSquare)+(∫ v, G₀ v ∂signedUnitSquare) := integral_add hF₀ hG₀
  have hBound : Integrable ((fun _ : ℝ × ℝ => K) + fun v => A*(E₁+E₂+E₃) v) signedUnitSquare :=
    (integrable_const _).add (hE.const_mul _)
  calc
    _ ≤ ∫ v, K+A*(E₁+E₂+E₃) v ∂signedUnitSquare :=
      integral_mono_ae (hF.sub hG).abs hBound hdom
    _ = K+A*((∫ v, E₁ v ∂signedUnitSquare)+(∫ v, E₂ v ∂signedUnitSquare)+
        (∫ v, E₃ v ∂signedUnitSquare)) := by
      rw [integral_add (f := fun _ => K) (g := fun v => A*(E₁+E₂+E₃) v)
        (integrable_const _) (hE.const_mul _),integral_const,integral_const_mul,
        hadd (hE₁.add hE₂) hE₃,hadd hE₁ hE₂]
      simp
    _ ≤ K+A*(144*ρ) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hstrip₁,hstrip₂,hstrip₃]) hA)
    _ = _ := by dsimp only [K,A,ρ]; ring

/-- Exact and frozen chart integrals both vanish outside the same active set. -/
theorem signedChartFreeze_off {g q d : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    (hq : 0 < q) (hqd : q ≤ d) (hd : d ≤ 1) {x y : Axis} {tx ty : Tail}
    (hx : x.Admissible g) (hy : y.Admissible g) (htx : tx.Unit) (hty : ty.Unit)
    (hx' : (x.append d tx).Admissible g) (hy' : (y.append d ty).Admissible g)
    {w : ℝ → ℝ} {K : Set ℝ} (hK : K ⊆ Iic (1/2:ℝ)) (hw : ∀ z, w z ≠ 0 → z ∈ K)
    (ha : ¬ SignedPrefixActive g d x y K) (e₁ e₂ e₃ : Bool) :
    (∫ v, signedChartTest g q (x.append d tx) (y.append d ty) w e₁ e₂ e₃ v ∂signedUnitSquare) = 0 ∧
    (∫ v, signedChartFrozenTest g q d x y tx ty w e₁ e₂ e₃ v ∂signedUnitSquare) = 0 := by
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_signedUnitSquare] with v hv
    let z := angle g q (x.append d tx) (y.append d ty) v
    by_cases hW : w z = 0
    · simp [signedChartTest,show w (angle g q (x.append d tx) (y.append d ty) v)=0 from hW]
    · have hz := hw z hW
      have hz' : z ≤ 1/2 := hK hz
      have hp : chartPulseParameter z ≤ 1/4 := by unfold chartPulseParameter; linarith only [hz']
      have hm : middle g q (x.append d tx) (y.append d ty) v ∉ Icc 0 1 :=
        fun h => ha (signedPrefixActive_of_actual hg hg' hq hqd hd hx hy htx hty hx' hy' hv hz h)
      have hpulse := signedResidualPulse_off e₂ hp hm
      simp only [signedChartTest,chartPulseProduct,← show
        z = angle g q (x.append d tx) (y.append d ty) v from rfl,hpulse,mul_zero,zero_mul,Pi.zero_apply]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_signedUnitSquare] with v hv
    let z := zZero g x y
    by_cases hW : w z = 0
    · exact by simp [signedChartFrozenTest,show w (zZero g x y)=0 from hW]
    · have hz := hw z hW
      have hz' : z ≤ 1/2 := hK hz
      have hp : chartPulseParameter z ≤ 1/4 := by unfold chartPulseParameter; linarith only [hz']
      have hm : frozenMiddle g q d x y tx ty v ∉ Icc 0 1 :=
        fun h => ha (signedPrefixActive_of_frozen hg hg' hq hqd hx hy htx hty hz hv h)
      have hpulse := signedResidualPulse_off e₂ hp hm
      simp only [signedChartFrozenTest,chartPulseProduct,← show z = zZero g x y from rfl,
        hpulse,mul_zero,zero_mul,Pi.zero_apply]

end Favard.TripleGeometry
