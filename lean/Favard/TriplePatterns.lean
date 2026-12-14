import Favard.TripleGeometry

/-! The two disjoint split levels for the unsigned cubic. The falling
factorials count unordered sets of two and three active addresses. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard.TriplePatterns

def left (t x : ℝ) := 4*x-normShift t
def right (t x : ℝ) := 4*x-(3-normShift t)
def pairs (n : ℕ) (t x : ℝ) := ((Z n t x)^2-Z n t x)/2
def triples (n : ℕ) (t x : ℝ) := ((Z n t x)^3-3*(Z n t x)^2+2*Z n t x)/6

/-- Contribution of a pair whose first split is precisely j digits below the given parent
and with s digits after the split. -/
def pairChart : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, s, t, x => Z s t (left t x)*Z s t (right t x)
  | j+1, s, t, x => fourCopies t (pairChart j s t) x

/-- Unsigned normalized chart. The close pair takes the left middle child
and the singleton takes the right middle child of the outer split. -/
def chart (j s : ℕ) (t x : ℝ) :=
  pairChart j s t (left t x) * Z (j+1+s) t (right t x)

private theorem integer_zero (t x : ℝ) : pairs 0 t x = 0 ∧ triples 0 t x = 0 := by
  by_cases h : x ∈ Icc (0:ℝ) 1 <;> norm_num [pairs,triples,Z,h]

private theorem shifted_ae {P : ℝ → Prop} (hP : ∀ᵐ x, P x) (a : ℝ) :
    ∀ᵐ x : ℝ, P (4*x-a) := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) (-a)).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r := (4:ℝ)) (by norm_num))).ae hP
  simpa only [Function.comp_apply,sub_eq_add_neg,smul_eq_mul] using h

private theorem four_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (t : ℝ) :
    fourCopies t f =ᵐ[volume] fourCopies t g := by
  filter_upwards [shifted_ae h 0,shifted_ae h (normShift t),shifted_ae h (3-normShift t),
    shifted_ae h 3] with x h₀ h₁ h₂ h₃
  simp only [sub_zero] at h₀
  unfold fourCopies
  rw [h₀,h₁,h₂,h₃]

private theorem shifted_integrable {f : ℝ → ℝ} (h : Integrable f) (a : ℝ) :
    Integrable (fun x : ℝ => f (4*x-a)) := (h.comp_sub_right a).comp_mul_left' (by norm_num)

private theorem times_Z {f : ℝ → ℝ} (h : Integrable f) (n : ℕ) (t a : ℝ) :
    Integrable (fun x : ℝ => f x * Z n t (4*x-a)) :=
  h.mul_bdd (shifted_integrable (integrable_Z n t) a).aestronglyMeasurable
    (c := (4:ℝ)^n) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Z_nonneg ..)]; exact Z_le_pow ..)

theorem integrable_Z_cube (n : ℕ) (t : ℝ) : Integrable (fun x => Z n t x ^ 3) := by
  simp only [pow_succ (Z n t _) 2]
  exact (integrable_Z_sq n t).mul_bdd (integrable_Z n t).aestronglyMeasurable
    (c := (4:ℝ)^n) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Z_nonneg ..)]; exact Z_le_pow ..)

private theorem integrable_pairs (n : ℕ) (t : ℝ) : Integrable (pairs n t) :=
  ((integrable_Z_sq n t).sub (integrable_Z n t)).div_const _
private theorem integrable_triples (n : ℕ) (t : ℝ) : Integrable (triples n t) :=
  (((integrable_Z_cube n t).sub ((integrable_Z_sq n t).const_mul 3)).add
    ((integrable_Z n t).const_mul 2)).div_const _

theorem integrable_pairChart (j s : ℕ) (t : ℝ) : Integrable (pairChart j s t) := by
  induction j with
  | zero => exact times_Z (shifted_integrable (integrable_Z s t) (normShift t)) s t (3-normShift t)
  | succ j ih => exact integrable_fourCopies ih t

theorem integrable_chart (j s : ℕ) (t : ℝ) : Integrable (chart j s t) :=
  times_Z (shifted_integrable (integrable_pairChart j s t) (normShift t)) _ _ _

/-- At a spatial point of full measure, either just one extreme child is live
or only the two specified middle children can be live. -/
private theorem child_cases (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ∀ᵐ x : ℝ, (Z n t (left t x)=0 ∧ Z n t (right t x)=0 ∧ Z n t (4*x-3)=0) ∨
      (Z n t (4*x)=0 ∧ Z n t (4*x-3)=0) ∨
      (Z n t (4*x)=0 ∧ Z n t (left t x)=0 ∧ Z n t (right t x)=0) := by
  have hd : 0 < 1+t := by linarith
  have hl : 1 ≤ normShift t := (le_div_iff₀ hd).2 (by linarith)
  have hu : normShift t ≤ 3/2 := (div_le_iff₀ hd).2 (by linarith)
  have h0 (y : ℝ) (hy : y < 0) : Z n t y = 0 :=
    le_antisymm (le_of_not_gt (fun hh => hy.not_ge (Z_pos_subset n (by linarith) hh).1)) (Z_nonneg ..)
  have h1 (y : ℝ) (hy : 1 < y) : Z n t y = 0 :=
    le_antisymm (le_of_not_gt (fun hh => hy.not_ge (Z_pos_subset n (by linarith) hh).2)) (Z_nonneg ..)
  filter_upwards [volume.ae_ne (1/4:ℝ),volume.ae_ne (3/4:ℝ)] with x hx hx'
  rcases lt_or_gt_of_ne hx with hh|hh
  · exact Or.inl ⟨h0 _ (by unfold left; linarith),h0 _ (by unfold right; linarith),h0 _ (by linarith)⟩
  rcases lt_or_gt_of_ne hx' with hh'|hh'
  · exact Or.inr (Or.inl ⟨h1 _ (by linarith),h0 _ (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨h1 _ (by linarith),h1 _ (by unfold left; linarith),
      h1 _ (by unfold right; linarith)⟩)

private theorem pair_step (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ∀ᵐ x : ℝ, pairs (n+1) t x = fourCopies t (pairs n t) x + pairChart 0 n t x := by
  filter_upwards [child_cases n ht ht'] with x h
  simp only [left,right] at h
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩ <;>
    simp only [pairs,fourCopies,Z_succ,pairChart,left,right, *] <;> ring

private theorem triple_step (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ∀ᵐ x : ℝ, triples (n+1) t x = fourCopies t (triples n t) x +
    pairs n t (left t x)*Z n t (right t x) + pairs n t (right t x)*Z n t (left t x) := by
  filter_upwards [child_cases n ht ht'] with x h
  simp only [left,right] at h
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩ <;>
    simp only [pairs,triples,fourCopies,Z_succ,left,right, *] <;> ring

private theorem reflected_cross (n : ℕ) (t : ℝ) :
    (∫ x, pairs n t (right t x)*Z n t (left t x)) =
      ∫ x, pairs n t (left t x)*Z n t (right t x) := by
  let f (x : ℝ) := pairs n t (left t x)*Z n t (right t x)
  have he (x : ℝ) : f (1-x) = pairs n t (right t x)*Z n t (left t x) := by
    have h₁ : left t (1-x) = 1-right t x := by unfold left right; ring
    have h₂ : right t (1-x) = 1-left t x := by unfold left right; ring
    simp only [f,pairs,h₁,h₂,Z_reflect]
  simpa only [he] using integral_sub_left_eq_self (μ := (volume : Measure ℝ)) f 1

/-- An outer split after common parent digits. The spatial Jacobian cancels their multiplicity. -/
theorem triple_integral_step (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (∫ x, triples (n+1) t x) = (∫ x, triples n t x) +
      2*∫ x, pairs n t (left t x)*Z n t (right t x) := by
  have h₁ := integrable_fourCopies (integrable_triples n t) t
  have h₂ := times_Z (shifted_integrable (integrable_pairs n t) (normShift t)) n t (3-normShift t)
  have h₃ := times_Z (shifted_integrable (integrable_pairs n t) (3-normShift t)) n t (normShift t)
  change Integrable (fun x => pairs n t (left t x)*Z n t (right t x)) at h₂
  change Integrable (fun x => pairs n t (right t x)*Z n t (left t x)) at h₃
  have h₁₂ : Integrable (fun x => fourCopies t (triples n t) x+
    pairs n t (left t x)*Z n t (right t x)) := h₁.add h₂
  rw [integral_congr_ae (triple_step n ht ht'),integral_add h₁₂ h₃,integral_add h₁ h₂,
    integral_fourCopies (integrable_triples n t),reflected_cross]
  ring

/-- Spatial partition into pair charts by their unique first differing digit. -/
theorem pairs_by_split (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    ∀ᵐ x : ℝ, pairs n t x = ∑ s ∈ Finset.range n, pairChart (n-1-s) s t x := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun x => by simpa using (integer_zero t x).1
  | succ n ih =>
    filter_upwards [pair_step n ht ht',four_congr (f := pairs n t)
      (g := fun x => ∑ s ∈ Finset.range n, pairChart (n-1-s) s t x) ih t] with x h₁ h₂
    rw [h₁,h₂,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self]
    congr 1
    unfold fourCopies
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [show n-s=(n-1-s)+1 by have := Finset.mem_range.mp hs; omega]
    rfl

theorem outer_by_inner (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (∫ x, pairs n t (left t x)*Z n t (right t x)) =
    ∑ s ∈ Finset.range n, ∫ x, chart (n-1-s) s t x := by
  have hh := shifted_ae (pairs_by_split n ht ht') (normShift t)
  have hsum : ∀ᵐ x : ℝ, pairs n t (left t x)*Z n t (right t x) =
      ∑ s ∈ Finset.range n, chart (n-1-s) s t x := by
    filter_upwards [hh] with x hx
    change pairs n t (left t x) = _ at hx
    rw [hx,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have he : n-1-s+1+s=n := by have := Finset.mem_range.mp hs; omega
    simp only [chart,he]
    rfl
  rw [integral_congr_ae hsum,integral_finsetSum _ (fun s _ => integrable_chart _ _ _)]

/-- All ordered triples of distinct addresses are assigned to exactly one pair of split
levels. The range records m digits after the first split and s digits after the last. -/
theorem distinct_triples_integral (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (∫ x, triples n t x) =
    2 * ∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, ∫ x, chart (m-1-s) s t x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero]
    simp [show triples 0 t = fun _ => 0 from funext (fun x => (integer_zero t x).2)]
  | succ n ih =>
    rw [triple_integral_step n ht ht',ih,outer_by_inner n ht ht',Finset.sum_range_succ,mul_add]

/-- Global disjoint twelve-pattern formula in the actual four-copy multiplicity.
It holds at every slope in the closed basic band. -/
theorem cubic_by_split (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (∫ x, (Z n t x)^3) = 3*energy n t-2 +
      12 * ∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, ∫ x, chart (m-1-s) s t x := by
  have h := distinct_triples_integral n ht ht'
  simp only [triples] at h
  have hI : Integrable (fun x => (Z n t x)^3-3*(Z n t x)^2) :=
    (integrable_Z_cube n t).sub ((integrable_Z_sq n t).const_mul 3)
  rw [integral_div, integral_add hI
    ((integrable_Z n t).const_mul 2),integral_sub (integrable_Z_cube n t)
    ((integrable_Z_sq n t).const_mul 3),integral_const_mul,integral_const_mul,integral_Z] at h
  change _ = 3*(∫ x, (Z n t x)^2)-2+_
  linarith

end Favard.TriplePatterns
