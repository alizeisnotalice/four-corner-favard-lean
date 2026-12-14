import Favard.SignedSpectrum
import Favard.TripleGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform boundary-strip estimates when the signed pulse parameters and
the argument of the middle pulse move simultaneously. -/
noncomputable section
open MeasureTheory Set
namespace Favard

def signedEdge (r a x : ℝ) : ℝ := (Icc (a-r) (a+r)).indicator (fun _ => 1) x

theorem signedEdge_nonneg (r a x : ℝ) : 0 ≤ signedEdge r a x := indicator_nonneg (fun _ _ => zero_le_one) x

private theorem signedEdge_eq (r a x : ℝ) : signedEdge r a x = if |x-a| ≤ r then 1 else 0 := by
  have he : x ∈ Icc (a-r) (a+r) ↔ |x-a| ≤ r := by rw [abs_le]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [signedEdge,indicator,he]

private theorem changeBand_change {r a b a' b' x y : ℝ}
    (ha : |a'-a| ≤ r) (hb : |b'-b| ≤ r) (hy : |y-x| ≤ r) :
    |changeBand a' b' y-changeBand a b x| ≤ signedEdge (2*r) a x + signedEdge (2*r) b x := by
  have h1 (a b x : ℝ) : 0 ≤ changeBand a b x ∧ changeBand a b x ≤ 1 := by
    by_cases h : x ∈ Ioc a b <;> simp [changeBand,h]
  have htriv : |changeBand a' b' y-changeBand a b x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(h1 a' b' y).1,(h1 a' b' y).2,(h1 a b x).1,(h1 a b x).2]
  by_cases h₁ : |x-a| ≤ 2*r
  · rw [signedEdge_eq _ a x,if_pos h₁]
    linarith [signedEdge_nonneg (2*r) b x]
  by_cases h₂ : |x-b| ≤ 2*r
  · rw [signedEdge_eq _ b x,if_pos h₂]
    linarith [signedEdge_nonneg (2*r) a x]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have e₁ : a' < y ↔ a < x := by
    rcases lt_abs.mp (lt_of_not_ge h₁) with h|h <;> constructor <;> intro _ <;> linarith
  have e₂ : y ≤ b' ↔ x ≤ b := by
    rcases lt_abs.mp (lt_of_not_ge h₂) with h|h <;> constructor <;> intro _ <;> linarith
  simp only [signedEdge_eq,h₁,h₂,↓reduceIte,changeBand,indicator,mem_Ioc,e₁,e₂,sub_self,abs_zero,add_zero,le_refl]

def signedPulseEdges (r p x : ℝ) : ℝ :=
  (signedEdge r (1/2-p/2) x + signedEdge r (1/2+p/2) x) +
    (signedEdge r (1/4) x + signedEdge r (1/4+p/2) x) +
    (signedEdge r (3/4-p/2) x + signedEdge r (3/4) x)

theorem signedPulseEdges_nonneg (r p x : ℝ) : 0 ≤ signedPulseEdges r p x :=
  add_nonneg (add_nonneg (add_nonneg (signedEdge_nonneg _ _ _) (signedEdge_nonneg _ _ _))
    (add_nonneg (signedEdge_nonneg _ _ _) (signedEdge_nonneg _ _ _)))
    (add_nonneg (signedEdge_nonneg _ _ _) (signedEdge_nonneg _ _ _))

theorem signedResidualPulse_change (e : Bool) {r p p' x x' : ℝ} (hp : |p'-p| ≤ 2*r) (hx : |x'-x| ≤ r) :
    |signedResidualPulse e p' x'-signedResidualPulse e p x| ≤ signedPulseEdges (2*r) p x := by
  have hr := (abs_nonneg _).trans hx
  have hp' : |p'/2-p/2| ≤ r := by rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hm (a : ℝ) : |(a-p'/2)-(a-p/2)| ≤ r := by simpa only [show (a-p'/2)-(a-p/2)= -(p'/2-p/2) by ring,abs_neg] using hp'
  have hplus (a : ℝ) : |(a+p'/2)-(a+p/2)| ≤ r := by simpa only [add_sub_add_left_eq_sub] using hp'
  have hconst (a : ℝ) : |a-a| ≤ r := by simpa
  have hb := changeBand_change (hm (1/2)) (hplus (1/2)) hx
  have hd := changeBand_change (hconst (1/4)) (hplus (1/4)) hx
  have he := changeBand_change (hm (3/4)) (hconst (3/4)) hx
  unfold signedResidualPulse birthPulse deathPulse signedPulseEdges
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals apply abs_le.mpr
  all_goals constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hd).1,(abs_le.mp hd).2,
    (abs_le.mp he).1,(abs_le.mp he).2]

theorem signedResidualPulse_bound (e : Bool) (p x : ℝ) : |signedResidualPulse e p x| ≤ 3 := by
  have h (a b : ℝ) : changeBand a b x ≤ 1 := by unfold changeBand; by_cases hx : x ∈ Ioc a b <;> simp [hx]
  refine (signedResidualPulse_abs_le e _ _).trans ?_
  unfold birthPulse deathPulse
  linarith only [h (1/2-p/2) (1/2+p/2),h (1/4) (1/4+p/2),h (3/4-p/2) (3/4)]

def signedUnitMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure signedUnitMeasure where
  measure_univ := by simp [signedUnitMeasure]

def signedUnitSquare := signedUnitMeasure.prod signedUnitMeasure

instance : IsProbabilityMeasure signedUnitSquare :=
  inferInstanceAs (IsProbabilityMeasure (signedUnitMeasure.prod signedUnitMeasure))

private theorem signedEdge_measurable (r t : ℝ) : Measurable (signedEdge r t) :=
  measurable_const.indicator measurableSet_Icc

private theorem signedEdge_bound (r t x : ℝ) : |signedEdge r t x| ≤ 1 := by
  rw [abs_of_nonneg (signedEdge_nonneg _ _ _),signedEdge_eq]
  split <;> norm_num

private theorem signedEdge_full {r t : ℝ} (hr : 0 ≤ r) : (∫ x, signedEdge r t x) = 2*r := by
  unfold signedEdge
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith)]
  simp
  ring

private theorem signedEdge_line {r a : ℝ} (hr : 0 ≤ r) (ha : 1/2 ≤ a) (b t : ℝ) :
    (∫ x, signedEdge r t (a*x+b) ∂signedUnitMeasure) ≤ 4*r := by
  have hpos : 0 < a := by linarith
  have he : (fun x => signedEdge r t (a*x+b)) =
      (Icc ((t-r-b)/a) ((t+r-b)/a)).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext x
    have hn : a*x+b ∈ Icc (t-r) (t+r) ↔ x ∈ Icc ((t-r-b)/a) ((t+r-b)/a) := by
      simp only [mem_Icc,div_le_iff₀ hpos,le_div_iff₀ hpos]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    simp only [signedEdge,indicator,hn]
  rw [he,integral_indicator_const _ measurableSet_Icc]
  rw [smul_eq_mul,mul_one]
  have hle : signedUnitMeasure.real (Icc ((t-r-b)/a) ((t+r-b)/a)) ≤ volume.real (Icc ((t-r-b)/a) ((t+r-b)/a)) :=
    ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.restrict_apply_le _ _)
  refine hle.trans ?_
  rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hpos.le),← sub_div,
    div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*r by positivity)]

private theorem signedEdge_square_int (r t : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun v => signedEdge r t (f v)) signedUnitSquare :=
  Integrable.of_bound ((signedEdge_measurable r t).comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun v => signedEdge_bound _ _ _)

theorem signedEdge_square_affine {r a : ℝ} (hr : 0 ≤ r) (ha : 1/2 ≤ a) (b c t : ℝ) :
    (∫ v : ℝ × ℝ, signedEdge r t (a*v.1+b*v.2+c) ∂signedUnitSquare) ≤ 4*r := by
  let F := fun v : ℝ × ℝ => signedEdge r t (a*v.1+b*v.2+c)
  have hi : Integrable F signedUnitSquare := signedEdge_square_int _ _ _ (by fun_prop)
  rw [signedUnitSquare,integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (4*r)) (fun y => ?_)).trans_eq (by simp)
  dsimp only [Function.uncurry,F]
  simpa only [add_assoc] using signedEdge_line hr ha (b*y+c) t

private theorem signedPulseEdges_square_int (r p : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun v => signedPulseEdges r p (f v)) signedUnitSquare :=
  (((signedEdge_square_int _ _ _ hf).add (signedEdge_square_int _ _ _ hf)).add
    ((signedEdge_square_int _ _ _ hf).add (signedEdge_square_int _ _ _ hf))).add
      ((signedEdge_square_int _ _ _ hf).add (signedEdge_square_int _ _ _ hf))

theorem signedPulseEdges_square_affine {r a : ℝ} (hr : 0 ≤ r) (ha : 1/2 ≤ a) (b c p : ℝ) :
    (∫ v : ℝ × ℝ, signedPulseEdges r p (a*v.1+b*v.2+c) ∂signedUnitSquare) ≤ 24*r := by
  let f := fun v : ℝ × ℝ => a*v.1+b*v.2+c
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi (t : ℝ) : Integrable (fun v => signedEdge r t (f v)) signedUnitSquare :=
    signedEdge_square_int _ _ _ hf
  have h (t : ℝ) : (∫ v, signedEdge r t (f v) ∂signedUnitSquare) ≤ 4*r :=
    signedEdge_square_affine hr ha b c t
  change (∫ v, signedPulseEdges r p (f v) ∂signedUnitSquare) ≤ _
  let E (t : ℝ) : ℝ × ℝ → ℝ := fun v => signedEdge r t (f v)
  change (∫ v, ((E (1/2-p/2) + E (1/2+p/2)) + (E (1/4) + E (1/4+p/2)) +
    (E (3/4-p/2) + E (3/4))) v ∂signedUnitSquare) ≤ _
  have hE (t : ℝ) : Integrable (E t) signedUnitSquare := hi t
  have hadd {F G : ℝ × ℝ → ℝ} (hF : Integrable F signedUnitSquare) (hG : Integrable G signedUnitSquare) :
      (∫ v, (F+G) v ∂signedUnitSquare) = (∫ v, F v ∂signedUnitSquare)+(∫ v, G v ∂signedUnitSquare) :=
    integral_add hF hG
  rw [hadd (((hE (1/2-p/2)).add (hE (1/2+p/2))).add ((hE (1/4)).add (hE (1/4+p/2))))
      ((hE (3/4-p/2)).add (hE (3/4))),
    hadd ((hE (1/2-p/2)).add (hE (1/2+p/2))) ((hE (1/4)).add (hE (1/4+p/2))),
    hadd (hE (1/2-p/2)) (hE (1/2+p/2)), hadd (hE (1/4)) (hE (1/4+p/2)),
    hadd (hE (3/4-p/2)) (hE (3/4))]
  linarith only [h (1/2-p/2),h (1/2+p/2),h (1/4),h (1/4+p/2),h (3/4-p/2),h (3/4)]

end Favard
