import Favard.TiltedPositiveBalanced

/-! Whole-line spatial estimates used to freeze a balanced suffix on a parameter bin. -/

noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard.TiltedPositiveAngular

open Favard.TiltedPositive Favard.BalancedSchedule

abbrev strip : Set ℝ := Set.Icc (3/2 - 19/92160) (3/2 : ℝ)

def wide : ℝ → ℝ := (Set.Icc (-3) (3 : ℝ)).indicator (fun _ => 1)

def SpatialMoment (h : ℤ) (r : ℕ) (C ρ : ℝ) : Prop :=
  ∀ U ∈ strip, ∀ b : ℕ,
    let f := ((tiltTransfer U h)^[b]) one
    Integrable (fun x => (f x)^r) ∧ (∫ x, (f x)^r) ≤ C * ρ^b

theorem strip_mem_window {U : ℝ} (hU : U ∈ strip) : U ∈ Set.Icc (0 : ℝ) 3 :=
  ⟨by linarith only [hU.1], by linarith only [hU.2]⟩

/-- Unnormalized Jensen, including a collection with total weight zero. -/
theorem weighted_pow_le {ι : Type*} {S : Finset ι} {r : ℕ} (hr : 0 < r)
    (w f : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, w i * f i)^r ≤ (∑ i ∈ S, w i)^(r-1) * ∑ i ∈ S, w i * (f i)^r := by
  let A := ∑ i ∈ S, w i
  have hA : 0 ≤ A := sum_nonneg hw
  by_cases hA₀ : A = 0
  · have hz (i : ι) (hi : i ∈ S) : w i = 0 :=
      le_antisymm ((single_le_sum hw hi : w i ≤ A).trans_eq hA₀) (hw i hi)
    have hzsum (F : ι → ℝ) : (∑ i ∈ S, w i*F i) = 0 := sum_eq_zero fun i hi => by simp [hz i hi]
    simp [hzsum, zero_pow hr.ne']
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA₀)
    have hJ := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (t := S)
      (w := fun i => w i / A) (p := f)
      (fun i hi => div_nonneg (hw i hi) hA)
      (by rw [← sum_div]; exact div_self hA₀) hf
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hJ
    calc
      _ = A^r * ((∑ i ∈ S, w i * f i)/A)^r := by
        rw [← mul_pow]
        congr 1
        field_simp
      _ ≤ A^r * ((∑ i ∈ S, w i * (f i)^r)/A) :=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg hA _)
      _ = _ := by
        rw [show A^r = A^(r-1)*A by nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ r)]; rw [pow_succ]]
        field_simp
        simp only [A, mul_comm]

theorem one_add_two_dom_wide (x : ℝ) : wide x ≤ one (x+2) + one x + one (x-2) := by
  have hn (y : ℝ) : 0 ≤ one y := profile_one.nonneg y
  by_cases hx : x ∈ Set.Icc (-3) (3 : ℝ)
  · have h := hx
    change -3 ≤ x ∧ x ≤ 3 at h
    rw [wide, indicator_of_mem hx]
    by_cases hleft : x ≤ -1
    · have hm : x+2 ∈ window := ⟨by linarith [h.1], by linarith⟩
      rw [show one (x+2) = 1 by simp [one, hm]]
      linarith only [hn x, hn (x-2)]
    · by_cases hright : 1 ≤ x
      · have hm : x-2 ∈ window := ⟨by linarith, by linarith [h.2]⟩
        rw [show one (x-2) = 1 by simp [one, hm]]
        linarith only [hn x, hn (x+2)]
      · have hm : x ∈ window := ⟨le_of_lt (lt_of_not_ge hleft), le_of_lt (lt_of_not_ge hright)⟩
        rw [show one x = 1 by simp [one, hm]]
        linarith only [hn (x-2), hn (x+2)]
  · rw [wide, indicator_of_notMem hx]
    exact add_nonneg (add_nonneg (hn _) (hn _)) (hn _)

private theorem iterate_measurable {ι : Type*} [Fintype ι] (p s : ι → ℝ)
    (b : ℕ) {f : ℝ → ℝ} (hf : Measurable f) : Measurable (((op p s)^[b]) f) := by
  induction b with
  | zero => exact hf
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    unfold op
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul (ih.comp (by fun_prop)))

private theorem iterate_add {ι : Type*} [Fintype ι] (p s : ι → ℝ) (b : ℕ) (f g : ℝ → ℝ) :
    ((op p s)^[b]) (fun x => f x + g x) =
      fun x => ((op p s)^[b]) f x + ((op p s)^[b]) g x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [op, mul_add, sum_add_distrib]

/-- Translation before iteration moves the spatial argument by the displacement divided by `4^b`. -/
theorem iterate_translate {ι : Type*} [Fintype ι] (p s : ι → ℝ)
    (b : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    ((op p s)^[b]) (fun x => f (x+a)) =
      fun x => ((op p s)^[b]) f (x+a/(4:ℝ)^b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    funext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold op
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show 4*(x+a/(4:ℝ)^(b+1))+s j =
        (4*x+s j)+a/(4:ℝ)^b by rw [pow_succ]; field_simp; ring]

private theorem three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {r : ℕ} (hr : 0 < r) : (a+b+c)^r ≤ (3:ℝ)^(r-1)*(a^r+b^r+c^r) := by
  let f (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
  have hf : ∀ i : Fin 3, i ∈ (univ : Finset (Fin 3)) → 0 ≤ f i := by
    intro i _
    fin_cases i <;> simp [f, ha, hb, hc]
  have h := weighted_pow_le (S := (univ : Finset (Fin 3))) hr (fun _ => (1:ℝ)) f
    (fun _ _ => zero_le_one) hf
  norm_num [f, Fin.sum_univ_succ] at h
  simpa only [add_assoc] using h

theorem iterate_nonneg {ι : Type*} [Fintype ι] {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    (b : ℕ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ ((op p s)^[b]) f x := by
  induction b with
  | zero => exact hf
  | succ b ih =>
    intro x
    rw [Function.iterate_succ_apply', op]
    exact mul_nonneg (by norm_num) (sum_nonneg fun d _ => mul_nonneg (hp d) (ih _))

/-- The enlarged test uses the same exponential rate as the unit test on the whole line. -/
theorem wide_moment_op {ι : Type*} [Fintype ι] {p s : ι → ℝ} (hp : ∀ d, 0 ≤ p d)
    {r : ℕ} (hr : 0 < r) (b : ℕ) {B : ℝ}
    (hf : Integrable (fun x => (((op p s)^[b]) one x)^r))
    (hbound : (∫ x, (((op p s)^[b]) one x)^r) ≤ B) :
    let F := ((op p s)^[b]) wide
    Integrable (fun x => (F x)^r) ∧ (∫ x, (F x)^r) ≤ (3:ℝ)^r * B := by
  let f := ((op p s)^[b]) one
  let F := ((op p s)^[b]) wide
  let a := (2:ℝ)/(4:ℝ)^b
  change Integrable (fun x => (f x)^r) at hf
  have hf₀ (x : ℝ) : 0 ≤ f x := iterate_nonneg hp b (fun y => profile_one.nonneg y) x
  have hF₀ (x : ℝ) : 0 ≤ F x := iterate_nonneg hp b
    (fun y => by by_cases hy : y ∈ Set.Icc (-3) (3 : ℝ) <;> simp [wide, hy]) x
  have hmono : Monotone (op p s) := fun f g hfg x =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hfg _) (hp d))
      (by norm_num)
  have hdom (x : ℝ) : F x ≤ f (x+a)+f x+f (x+(-a)) := by
    have hbound' := hmono.iterate b (show wide ≤ fun x => one (x+2)+one x+one (x-2) from one_add_two_dom_wide) x
    rw [iterate_add, iterate_add, iterate_translate p s b one 2] at hbound'
    have he : (fun x => one (x-2)) = fun x => one (x+(-2:ℝ)) := by simp [sub_eq_add_neg]
    rw [he, iterate_translate p s b one (-2)] at hbound'
    simpa only [a, f, F, neg_div] using hbound'
  have hPoint (x : ℝ) : (F x)^r ≤ (3:ℝ)^(r-1) * ((f (x+a))^r+(f x)^r+(f (x+(-a)))^r) :=
    (pow_le_pow_left₀ (hF₀ x) (hdom x) r).trans (three_pow_le (hf₀ _) (hf₀ _) (hf₀ _) hr)
  have hM : Measurable F := iterate_measurable p s b (measurable_const.indicator measurableSet_Icc)
  have hI₁ : Integrable (fun x => (f (x+a))^r) := hf.comp_add_right a
  have hI₂ : Integrable (fun x => (f (x+(-a)))^r) := hf.comp_add_right (-a)
  have hI := ((hI₁.add hf).add hI₂).const_mul ((3:ℝ)^(r-1))
  have hiF : Integrable (fun x => (F x)^r) := by
    refine hI.mono' (hM.pow_const r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hF₀ x) _), Pi.add_apply] using hPoint x
  refine ⟨hiF, ?_⟩
  calc
    _ ≤ ∫ x, (3:ℝ)^(r-1) * ((f (x+a))^r+(f x)^r+(f (x+(-a)))^r) :=
      integral_mono hiF hI hPoint
    _ = (3:ℝ)^r * ∫ x, (f x)^r := by
      rw [integral_const_mul]
      have hI₁' : Integrable (fun x => (f (x+a))^r + (f x)^r) := hI₁.add hf
      rw [integral_add hI₁' hI₂, integral_add hI₁ hf]
      rw [integral_add_right_eq_self (fun x => (f x)^r) a,
        integral_add_right_eq_self (fun x => (f x)^r) (-a)]
      rw [show (3:ℝ)^r = (3:ℝ)^(r-1)*3 by nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ r)]; rw [pow_succ]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

theorem wide_moment {h : ℤ} {r : ℕ} (hr : 0 < r) {C ρ : ℝ}
    (hm : SpatialMoment h r C ρ) (U : ℝ) (hU : U ∈ strip) (b : ℕ) :
    let F := ((tiltTransfer U h)^[b]) wide
    Integrable (fun x => (F x)^r) ∧ (∫ x, (F x)^r) ≤ (3:ℝ)^r * C * ρ^b := by
  obtain ⟨hI,hB⟩ := hm U hU b
  dsimp only
  simpa only [op_eq_balanced, mul_assoc] using
    wide_moment_op (s := pairShift U) (balancedProb_nonneg h) hr b
      (by simpa only [op_eq_balanced] using hI) (by simpa only [op_eq_balanced] using hB)

/-- Affine substitution on a parameter bin, bounded above by the whole spatial integral. -/
theorem integral_affine_le {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (S : Set ℝ) :
    IntegrableOn (fun x => f (a*x+b)) S ∧
      (∫ x in S, f (a*x+b)) ≤ |a|⁻¹ * ∫ x, f x := by
  have hcomp : Integrable (fun x => f (a*x+b)) := (hf.comp_add_right b).comp_mul_left' ha
  refine ⟨hcomp.integrableOn, (setIntegral_le_integral hcomp (ae_of_all _ fun x => hn _)).trans_eq ?_⟩
  change (∫ x, (fun y => f (y+b)) (a*x)) = _
  rw [Measure.integral_comp_mul_left (fun y => f (y+b)) a, integral_add_right_eq_self]
  simp [abs_inv, smul_eq_mul]

theorem spatialMoment_first (h : ℤ) : SpatialMoment h 1 2 1 := by
  intro U hU b
  have hp := balancedProb_nonneg h
  have hs := pairShift_abs_le (strip_mem_window hU)
  have hmass {F : ℝ → ℝ} (hI : Integrable F) :
      (∫ x, tiltTransfer U h F x) = ∫ x, F x := by
    have hweight : Weight (fun _ => (1:ℝ)) :=
      ⟨measurable_const, fun _ => zero_le_one, 1, fun _ => le_rfl⟩
    have ha (y : ℝ) : adj (balancedProb h) (pairShift U) (fun _ => 1) y = 1 := by
      simpa [adj] using balancedProb_sum h
    simpa only [one_mul, ha, op_eq_balanced] using adjoint (balancedProb h) (pairShift U) hweight hI
  have hProfile (n : ℕ) : Profile (((tiltTransfer U h)^[n]) one) := by
    simpa only [op_eq_balanced] using profile_iterate hp hs profile_one n
  have hI : (∫ x, ((tiltTransfer U h)^[b]) one x) = 2 := by
    induction b with
    | zero =>
      rw [Function.iterate_zero_apply, one, integral_indicator measurableSet_Icc, setIntegral_const,
        measureReal_def, Real.volume_Icc]
      norm_num [smul_eq_mul]
    | succ b ih => rw [Function.iterate_succ_apply', hmass (hProfile b).integrable, ih]
  simpa only [pow_one, one_pow, mul_one] using And.intro (hProfile b).integrable hI.le

theorem spatialMoment_144 (q : ℕ) :
    SpatialMoment (-144) (q+1) (balancedProfileConstant q BalancedRows.row144) (Real.exp (29/100)^q) := by
  intro U hU b
  have hδ : 3/2-U ∈ Set.Icc (0 : ℝ) (19/92160) :=
    ⟨by linarith only [hU.2], by linarith only [hU.1]⟩
  rw [show U = 3/2-(3/2-U) by ring]
  exact balanced_moment_144 q b hδ

theorem spatialMoment_120 (q : ℕ) :
    SpatialMoment (-120) (q+1) (balancedProfileConstant q BalancedRows.row120) (Real.exp (6/25)^q) := by
  intro U hU b
  have hδ : 3/2-U ∈ Set.Icc (0 : ℝ) (19/92160) :=
    ⟨by linarith only [hU.2], by linarith only [hU.1]⟩
  rw [show U = 3/2-(3/2-U) by ring]
  exact balanced_moment_120 q b hδ

theorem spatialMoment_72 (q : ℕ) :
    SpatialMoment (-72) (q+1) (balancedProfileConstant q BalancedRows.row72) (Real.exp (3/20)^q) := by
  intro U hU b
  have hδ : 3/2-U ∈ Set.Icc (0 : ℝ) (19/92160) :=
    ⟨by linarith only [hU.2], by linarith only [hU.1]⟩
  rw [show U = 3/2-(3/2-U) by ring]
  exact balanced_moment_72 q b hδ

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.wide_moment
#print axioms Favard.TiltedPositiveAngular.spatialMoment_first
