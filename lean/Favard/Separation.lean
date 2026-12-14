import Favard.Geometry
import Favard.Symmetry

/-!
# Exact separation on the low-slope bands

The extra refinement of the second coordinate leaves a mixed-depth projection
unchanged when its coefficient is in `[0,2]`. At the separation endpoint the
two translated pieces touch, so the length argument uses a.e. disjointness.
-/

noncomputable section
open MeasureTheory Set
namespace Favard

private theorem cantor_digit {n : ℕ} {x : ℝ} :
    x ∈ cantor (n + 1) ↔
      ∃ a : ℝ, (a = 0 ∨ a = 3) ∧ ∃ u ∈ cantor n, x = (u + a) / 4 := by
  rw [cantor]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨0, Or.inl rfl, u, hu, by simp⟩
    · exact ⟨3, Or.inr rfl, u, hu, rfl⟩
  · rintro ⟨a, ha, u, hu, rfl⟩
    rcases ha with rfl | rfl
    · exact Or.inl ⟨u, hu, by simp⟩
    · exact Or.inr ⟨u, hu, rfl⟩

/-- Four endpoint translates of the unit interval already cover the hull. -/
private theorem fill_unit {t z : ℝ} (ht' : t ≤ 2)
    (hz : 0 ≤ z) (hz' : z ≤ 1 + t) :
    ∃ u ∈ cantor 0, ∃ v ∈ cantor 1, u + t * v = z := by
  have h0 : (0 : ℝ) ∈ cantor 0 := by norm_num [cantor]
  have h1 : (1 : ℝ) ∈ cantor 0 := by norm_num [cantor]
  have h (a v : ℝ) (ha : a = 0 ∨ a = 3) (hv : v ∈ cantor 0)
      (hlo : t * ((v + a) / 4) ≤ z) (hhi : z ≤ 1 + t * ((v + a) / 4)) :
      ∃ u ∈ cantor 0, ∃ w ∈ cantor 1, u + t * w = z := by
    refine ⟨z - t * ((v + a) / 4), ?_, (v + a) / 4,
      cantor_digit.mpr ⟨a, ha, v, hv, rfl⟩, by ring⟩
    rw [cantor, mem_Icc]
    constructor <;> linarith
  by_cases h₀ : z ≤ 1
  · exact h 0 0 (.inl rfl) h0 (by linarith) (by linarith)
  by_cases h₁ : z ≤ 1 + t / 4
  · exact h 0 1 (.inl rfl) h1 (by linarith) (by linarith)
  by_cases h₂ : z ≤ 1 + 3 * t / 4
  · exact h 3 0 (.inr rfl) h0 (by linarith) (by linarith)
  exact h 3 1 (.inr rfl) h1 (by linarith) (by linarith)

/-- Refine only the second coordinate. At each induction step the two leading
digits stay fixed, reducing the gap-filling problem to the unit interval. -/
theorem fill_last_gap (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    {x y : ℝ} (hx : x ∈ cantor n) (hy : y ∈ cantor n) :
    ∃ u ∈ cantor n, ∃ v ∈ cantor (n + 1), u + t * v = x + t * y := by
  induction n generalizing x y with
  | zero =>
    rw [cantor, mem_Icc] at hx hy
    exact fill_unit ht' (add_nonneg hx.1 (mul_nonneg ht hy.1))
      (add_le_add hx.2 (mul_le_of_le_one_right ht hy.2))
  | succ n ih =>
    obtain ⟨a, ha, x₀, hx₀, rfl⟩ := cantor_digit.mp hx
    obtain ⟨b, hb, y₀, hy₀, rfl⟩ := cantor_digit.mp hy
    obtain ⟨u, hu, v, hv, huv⟩ := ih hx₀ hy₀
    refine ⟨(u + a) / 4, cantor_digit.mpr ⟨a, ha, u, hu, rfl⟩,
      (v + b) / 4, cantor_digit.mpr ⟨b, hb, v, hv, rfl⟩, ?_⟩
    linarith only [huv]

/-- The mixed-depth projection agrees exactly, including all boundary points. -/
theorem projected_mixed_depth (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : b ≤ 2 * a) :
    projected n a b =
      (fun p : ℝ × ℝ => a * p.1 + b * p.2) '' (cantor n ×ˢ cantor (n + 1)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := fill_last_gap n (div_nonneg hb ha.le)
      ((div_le_iff₀ ha).mpr hab) hx hy
    refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
    dsimp
    field_simp at huv
    linarith only [huv]
  · exact image_mono (Set.prod_mono (Subset.refl _) (cantor_antitone (Nat.le_succ n)))

/-- The two first-coordinate pieces after filling the gaps in the second one. -/
theorem projected_separation (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    projected (n + 1) 1 s = projected n (1/4) s ∪
      (fun z : ℝ => 3/4 + z) '' projected n (1/4) s := by
  rw [projected_mixed_depth n (by norm_num : (0 : ℝ) < 1/4) hs (by linarith)]
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change x ∈ cantor (n + 1) at hx
    rw [cantor] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨(u, y), ⟨hu, hy⟩, by dsimp; ring⟩
    · exact Or.inr ⟨_, ⟨(u, y), ⟨hu, hy⟩, rfl⟩, by dsimp; ring⟩
  · rintro _ (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩)
    · refine ⟨(x / 4, y), ⟨?_, hy⟩, by dsimp; ring⟩
      exact Or.inl ⟨x, hx, rfl⟩
    · refine ⟨((x + 3) / 4, y), ⟨?_, hy⟩, by dsimp; ring⟩
      exact Or.inr ⟨x, hx, rfl⟩

/-- Even at the largest admissible slope, any intersection lies at `3/4`. -/
theorem projected_separation_aeDisjoint (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    AEDisjoint volume (projected n (1/4) s)
      ((fun z : ℝ => 3/4 + z) '' projected n (1/4) s) := by
  have h := projected_subset_Icc n (by norm_num : (0 : ℝ) ≤ 1/4) hs
  apply measure_mono_null _ (measure_singleton (3/4 : ℝ))
  rintro _ ⟨hx, y, hy, rfl⟩
  apply mem_singleton_iff.mpr
  linarith [(h hx).2, (h hy).1]

theorem slopeLength_separation_pieces (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    slopeLength (n + 1) s = 2 * projLength n (1/4) s := by
  have h₁ := isCompact_projected n (1/4) s
  have h₂ := h₁.image (f := fun z : ℝ => 3/4 + z) (by fun_prop)
  unfold slopeLength projLength
  rw [projected_separation n hs hs',
    measureReal_union₀ h₂.measurableSet.nullMeasurableSet
      (projected_separation_aeDisjoint n hs hs') h₁.measure_lt_top.ne h₂.measure_lt_top.ne,
    Measure.real, Measure.real, image_add_left, measure_preimage_add, two_mul]

/-- Exact one-step separation, including zero and the touching slope. -/
theorem slopeLength_separation (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    slopeLength (n + 1) s = (1/2) * slopeLength n (4*s) := by
  have h := projLength_scale n 1 (4*s) (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [mul_one, show (1/4 : ℝ) * (4*s) = s by ring] at h
  rw [slopeLength_separation_pieces n hs hs', h]
  unfold slopeLength
  ring

/-- Interchanging the two coordinates gives the reciprocal-slope form. -/
theorem slopeLength_reflection (n : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    slopeLength (n + 1) s = 2*s * slopeLength n (1/(4*s)) := by
  have h := projLength_scale n 1 (1/(4*s)) hs.le
  rw [mul_one, show s * (1/(4*s)) = 1/4 by field_simp] at h
  rw [slopeLength_separation_pieces n hs.le hs', projLength_swap, h]
  unfold slopeLength
  ring

/-- Change of variables from the right of the touching slope to its left. -/
theorem slopeLength_reflection_at (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) :
    slopeLength (n + 1) (1/(4*t)) = (1/(2*t)) * slopeLength n t := by
  have ht₀ : 0 < t := by linarith
  have hs : 0 < 1/(4*t) := by positivity
  have hs' : 1/(4*t) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [slopeLength_reflection n hs hs', show 1/(4*(1/(4*t))) = t by field_simp,
    show 2*(1/(4*t)) = 1/(2*t) by field_simp; norm_num]

/-- The last slope after expanding by `4^m` may range all the way up to two. -/
theorem slopeLength_separation_iterate_of_mul_le (n m : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hs' : 4^m * s ≤ 2) :
    slopeLength (n + m) s = (1/2)^m * slopeLength n (4^m * s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hs₄ : 0 ≤ 4*s := by positivity
    have ht : (4 : ℝ)^m * (4*s) ≤ 2 := by
      rw [← mul_assoc, ← pow_succ]
      exact hs'
    have hpow : 1 ≤ (4 : ℝ)^m := one_le_pow₀ (by norm_num)
    have hhalf : s ≤ 1/2 := by
      linarith [mul_le_mul_of_nonneg_right hpow hs₄]
    rw [Nat.add_succ, slopeLength_separation (n + m) hs hhalf, ih hs₄ ht,
      pow_succ, pow_succ, mul_assoc ((4 : ℝ)^m)]
    ring

/-- Separation on all the closed bands used to fold the angular integral. -/
theorem slopeLength_separation_iterate (n m : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ (1/4)^m) :
    slopeLength (n + m) s = (1/2)^m * slopeLength n (4^m * s) := by
  apply slopeLength_separation_iterate_of_mul_le n m hs
  calc
    (4 : ℝ)^m * s ≤ (4 : ℝ)^m * (1/4 : ℝ)^m :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
    _ ≤ 2 := by norm_num

theorem slopeLength_separation_sub {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ (1/4)^m) :
    slopeLength n s = (1/2)^m * slopeLength (n - m) (4^m * s) := by
  simpa only [Nat.sub_add_cancel hm] using slopeLength_separation_iterate (n - m) m hs hs'

end Favard
