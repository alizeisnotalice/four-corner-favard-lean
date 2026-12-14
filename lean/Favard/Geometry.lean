import Favard.Basic

/-! Compactness, nesting, reflection and elementary length bounds at every finite stage. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem isCompact_cantor (n : ℕ) : IsCompact (cantor n) := by
  induction n with
  | zero => exact isCompact_Icc
  | succ n ih =>
    rw [cantor]
    exact (ih.image (by fun_prop)).union (ih.image (by fun_prop))

theorem isCompact_squares (n : ℕ) : IsCompact (squares n) :=
  (isCompact_cantor n).prod (isCompact_cantor n)

theorem isCompact_projected (n : ℕ) (a b : ℝ) : IsCompact (projected n a b) :=
  (isCompact_squares n).image (by fun_prop)

theorem cantor_subset_Icc (n : ℕ) : cantor n ⊆ Icc 0 1 := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [cantor]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
      obtain ⟨h₀, h₁⟩ := ih hx <;> constructor <;> linarith

theorem zero_mem_cantor (n : ℕ) : 0 ∈ cantor n := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [cantor]
    exact Or.inl ⟨0, ih, zero_div _⟩

theorem one_sub_mem_cantor {n : ℕ} {x : ℝ} (hx : x ∈ cantor n) :
    1 - x ∈ cantor n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨h₀, h₁⟩ := cantor_subset_Icc 0 hx
    exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩
  | succ n ih =>
    rw [cantor] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨1 - y, ih hy, by ring⟩
    · exact Or.inl ⟨1 - y, ih hy, by ring⟩

theorem one_mem_cantor (n : ℕ) : 1 ∈ cantor n := by
  simpa using one_sub_mem_cantor (zero_mem_cantor n)

theorem cantor_antitone : Antitone cantor := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact cantor_subset_Icc 1
  | succ n ih =>
    change cantor (n + 1 + 1) ⊆ cantor (n + 1)
    rw [cantor, cantor]
    exact union_subset_union (image_mono ih) (image_mono ih)

theorem squares_antitone : Antitone squares :=
  fun _ _ h => Set.prod_mono (cantor_antitone h) (cantor_antitone h)

theorem projected_antitone (a b : ℝ) : Antitone (fun n => projected n a b) :=
  fun _ _ h => image_mono (squares_antitone h)

theorem projLength_antitone (a b : ℝ) : Antitone (fun n => projLength n a b) :=
  fun m _ h => measureReal_mono (projected_antitone a b h)
    (isCompact_projected m a b).measure_lt_top.ne

/-- The leftmost basic interval survives at every stage. -/
theorem Icc_subset_cantor (n : ℕ) : Icc 0 ((1 / 4 : ℝ) ^ n) ⊆ cantor n := by
  induction n with
  | zero => simp [cantor]
  | succ n ih =>
    rw [cantor, pow_succ]
    rintro x ⟨hx, hx'⟩
    exact Or.inl ⟨4 * x, ih ⟨by linarith, by linarith⟩, by ring⟩

theorem projected_subset_Icc (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    projected n a b ⊆ Icc 0 (a + b) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hx, hx'⟩ := cantor_subset_Icc n hp.1
  obtain ⟨hy, hy'⟩ := cantor_subset_Icc n hp.2
  exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
    add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')⟩

theorem projLength_nonneg (n : ℕ) (a b : ℝ) : 0 ≤ projLength n a b :=
  measureReal_nonneg

theorem projLength_le_add (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    projLength n a b ≤ a + b := by
  calc
    _ ≤ volume.real (Icc 0 (a + b)) := measureReal_mono (projected_subset_Icc n ha hb) isCompact_Icc.measure_lt_top.ne
    _ = _ := by rw [Real.volume_real_Icc_of_le (add_nonneg ha hb), sub_zero]

/-- A horizontal slice with second coordinate zero works for either sign of b. -/
theorem Icc_subset_projected (n : ℕ) {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    Icc 0 (a * (1 / 4 : ℝ) ^ n) ⊆ projected n a b := by
  rintro x ⟨hx, hx'⟩
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul] at hx'
    exact ⟨(0, 0), ⟨zero_mem_cantor n, zero_mem_cantor n⟩, by simp [le_antisymm hx' hx]⟩
  · refine ⟨(x / a, 0), ⟨Icc_subset_cantor n ⟨div_nonneg hx ha, ?_⟩,
      zero_mem_cantor n⟩, ?_⟩
    · exact (div_le_iff₀ ha').mpr (by rwa [mul_comm])
    · simp [mul_div_cancel₀ _ ha'.ne']

theorem projLength_lower (n : ℕ) {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    a * (1 / 4 : ℝ) ^ n ≤ projLength n a b := by
  calc
    _ = volume.real (Icc 0 (a * (1 / 4 : ℝ) ^ n)) := by
      rw [Real.volume_real_Icc_of_le (by positivity), sub_zero]
    _ ≤ _ := measureReal_mono (Icc_subset_projected n b ha)
      (isCompact_projected n a b).measure_lt_top.ne

theorem projLength_pos (n : ℕ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    0 < projLength n a b :=
  lt_of_lt_of_le (by positivity) (projLength_lower n b ha.le)

theorem slopeLength_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : slopeLength n t ≤ 1 + t :=
  projLength_le_add n zero_le_one ht

theorem slopeLength_pos (n : ℕ) (t : ℝ) : 0 < slopeLength n t :=
  projLength_pos n t zero_lt_one

end Favard
