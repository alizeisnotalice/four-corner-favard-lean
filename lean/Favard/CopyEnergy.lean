import Favard.Tiles

/-! Energy of finite families of translated subtrees, and the two stopping costs.
The indices are word labels. No injectivity of the starting positions is needed. -/

noncomputable section
open MeasureTheory Filter
namespace Favard

variable {ι κ : Type*}

/-- Each level-j prefix gives one translated copy of the remaining l levels. -/
def copySum (j l : ℕ) (t : ℝ) (s : Finset κ) (start : κ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, Z l t (4^j * (x - start i))

/-- The normalized translation of the leading digit. Labels are ordered by
their positions at the tiling slope, as in `HasTiles`. -/
def prefixShift (b : ℕ) (t : ℝ) : ℝ :=
  if b = 0 then 0 else if b = 1 then normShift t else if b = 2 then 3 - normShift t else 3

/-- The left endpoint for the prefix labeled i (meaningful for i < 4^j). -/
def prefixStart : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | j+1, i, t => (prefixStart j (i % 4^j) t + prefixShift (i / 4^j) t) / 4

private theorem prefix_blocks (M d : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (M*d), f a =
      ∑ b ∈ Finset.range d, ∑ i ∈ Finset.range M, f (i + M*b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_comm (M*d)]

/-- Exact decomposition down to every subsequent depth. Each prefix has
one label, including endpoints and coincidences, for every real slope. -/
theorem Z_prefix_expansion (j l : ℕ) (t x : ℝ) :
    Z (l+j) t x = copySum j l t (Finset.range (4^j)) (fun i => prefixStart j i t) x := by
  induction j generalizing x with
  | zero => simp [copySum, prefixStart]
  | succ j ih =>
    let M := 4^j
    have hM : 0 < M := by dsimp [M]; positivity
    have hb (b : ℕ) :
        (∑ i ∈ Finset.range M, Z l t ((4 : ℝ)^(j+1) *
          (x - prefixStart (j+1) (i+M*b) t))) = Z (l+j) t (4*x - prefixShift b t) := by
      rw [ih]
      unfold copySum
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      change Z l t (_ * (x - (prefixStart j ((i+M*b) % M) t +
        prefixShift ((i+M*b) / M) t) / 4)) = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi', Nat.add_mul_div_left _ _ hM,
        Nat.div_eq_of_lt hi', zero_add, pow_succ]
      congr 1
      ring
    unfold copySum
    rw [show (4:ℕ)^(j+1) = M*4 from pow_succ _ _, prefix_blocks]
    simp_rw [hb]
    rw [Nat.add_succ, Z_succ]
    norm_num [Finset.sum_range_succ, prefixShift]

private def prefixDigitCoeff (b : ℕ) : ℝ :=
  if b = 1 then 2 else if b = 2 then -2 else 0

/-- The affine coefficient of the prefix start in the tilt parameter. -/
def prefixCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j+1, i => (prefixCoeff j (i % 4^j) + prefixDigitCoeff (i / 4^j)) / 4

private theorem prefixShift_affine {b : ℕ} (hb : b < 4) {t : ℝ} (ht : 0 ≤ t) :
    prefixShift b t = (b : ℝ) + prefixDigitCoeff b * tilt t := by
  have hp : 0 < 1+t := by linarith
  interval_cases b <;> norm_num [prefixShift, prefixDigitCoeff, normShift, tilt] <;>
    field_simp <;> ring

/-- The recursive endpoints are precisely the affine starts used in the
tiling representation, also away from the basic slope band. -/
theorem prefixStart_eq_tileStart (j i : ℕ) (hi : i < 4^j) {t : ℝ} (ht : 0 ≤ t) :
    prefixStart j i t = tileStart (4^j) i (prefixCoeff j i) t := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, prefixStart, prefixCoeff, tileStart]
  | succ j ih =>
    let M : ℕ := 4^j
    have hM : 0 < M := by dsimp [M]; positivity
    have hd : i/M < 4 := (Nat.div_lt_iff_lt_mul hM).mpr (by
      simpa [M, pow_succ, Nat.mul_comm] using hi)
    have hn : ((i % M : ℕ) : ℝ) + (M : ℝ) * ((i / M : ℕ) : ℝ) = i := by
      exact_mod_cast Nat.mod_add_div i M
    change (prefixStart j (i % M) t + prefixShift (i/M) t) / 4 =
      tileStart (M*4) i ((prefixCoeff j (i%M) + prefixDigitCoeff (i/M))/4) t
    rw [ih _ (Nat.mod_lt _ hM), prefixShift_affine hd ht]
    change (tileStart M (i%M) (prefixCoeff j (i%M)) t +
      (((i/M:ℕ):ℝ) + prefixDigitCoeff (i/M) * tilt t))/4 = _
    unfold tileStart
    push_cast
    have hp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp
    linarith only [hn]

/-- The coefficient sequence of the full prefix expansion also witnesses
the original `HasTiles` statement, with the same indexing and endpoints. -/
theorem hasTiles_prefixCoeff (j : ℕ) : HasTiles j (prefixCoeff j) := by
  refine ⟨?_, ?_, ?_⟩
  · have hb (n i : ℕ) : |prefixCoeff n i| ≤ 1 := by
      induction n generalizing i with
      | zero => norm_num [prefixCoeff]
      | succ n ih =>
        have hh := abs_le.mp (ih (i % 4^n))
        unfold prefixCoeff prefixDigitCoeff
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    exact fun i _ => hb j i
  · intro i hi t ht ht'
    have h0 : 0 ≤ t := by linarith
    rw [← prefixStart_eq_tileStart j i hi h0]
    have hp : 0 < 1+t := by linarith
    have hlo : 0 ≤ normShift t := div_nonneg (by linarith) hp.le
    have hhi : normShift t ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
    have hh (n k : ℕ) : 0 ≤ prefixStart n k t := by
      induction n generalizing k with
      | zero => simp [prefixStart]
      | succ n ih =>
        have hu := ih (k % 4^n)
        unfold prefixStart prefixShift
        split_ifs <;> linarith
    exact hh j i
  · intro t ht _ x
    have h0 : 0 ≤ t := by linarith
    have hpow : 0 < (4 : ℝ)^j := by positivity
    have h := Z_prefix_expansion j 0 t x
    rw [Nat.zero_add] at h
    refine h.trans (Finset.sum_congr rfl fun i hi => ?_)
    dsimp only
    rw [prefixStart_eq_tileStart j i (Finset.mem_range.mp hi) h0]
    let a := tileStart (4^j) i (prefixCoeff j i) t
    have hm : (4:ℝ)^j * (x-a) ∈ Set.Icc (0:ℝ) 1 ↔ x ∈ Set.Icc a (a+1/(4:ℝ)^j) := by
      simp only [Set.mem_Icc, mul_nonneg_iff_of_pos_left hpow, sub_nonneg,
        ← le_div_iff₀' hpow]
      constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx, by linarith⟩
    change (Set.Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) ((4:ℝ)^j * (x-a)) =
      (Set.Icc a (a+1/((↑(4^j:ℕ)):ℝ))).indicator (fun _ => (1:ℝ)) x
    push_cast
    simp only [Set.indicator, hm]

theorem integral_copy_sq (j l : ℕ) (t a : ℝ) :
    (∫ x : ℝ, Z l t (4^j * (x - a)) ^ 2) = ((4 : ℝ)^j)⁻¹ * energy l t := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Z l t (4^j * x) ^ 2) a,
    Measure.integral_comp_mul_left (fun y => Z l t y ^ 2) (4^j),
    abs_of_pos (by positivity), smul_eq_mul]
  rfl

theorem integrable_copySum_sq (j l : ℕ) (t : ℝ) (s : Finset κ) (start : κ → ℝ) :
    Integrable (fun x => copySum j l t s start x ^ 2) := by
  have hi : Integrable (copySum j l t s start) :=
    integrable_finsetSum s fun i _ =>
      ((integrable_Z l t).comp_mul_left' (R := 4^j) (by positivity)).comp_sub_right (start i)
  simp_rw [sq]
  apply hi.mul_bdd hi.aestronglyMeasurable (c := s.card * (4 : ℝ)^l)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ copySum j l t s start x from
    Finset.sum_nonneg fun _ _ => Z_nonneg _ _ _)]
  unfold copySum
  simpa using (Finset.sum_le_sum (s := s) fun i _ => Z_le_pow l t (4^j * (x - start i)))

/-- Stopped-energy (4), including the empty family and coincident copies. -/
theorem copySum_energy_le (j l : ℕ) (t : ℝ) (s : Finset κ) (start : κ → ℝ) :
    (∫ x, copySum j l t s start x ^ 2) ≤
      (s.card : ℝ)^2 * ((4 : ℝ)^j)⁻¹ * energy l t := by
  have hi (i : κ) : Integrable (fun x => Z l t (4^j * (x - start i)) ^ 2) :=
    ((integrable_Z_sq l t).comp_mul_left' (R := 4^j) (by positivity)).comp_sub_right (start i)
  calc
    _ ≤ ∫ x : ℝ, (s.card : ℝ) * ∑ i ∈ s, Z l t (4^j * (x - start i)) ^ 2 := by
      apply integral_mono (integrable_copySum_sq j l t s start)
        ((integrable_finsetSum s fun i _ => hi i).const_mul _)
      intro x
      simpa [copySum] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun i => Z l t (4^j * (x - start i)))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum s (fun i _ => hi i)]
      simp only [integral_copy_sq, Finset.sum_const, nsmul_eq_mul]
      ring

/-- At almost every active point, some cell's list accounts for the full
multiplicity. The lists can overlap, and exceptional endpoints are allowed. -/
def CopyCover (k j l : ℕ) (t : ℝ) (w : ℝ → ℝ)
    (cells : Finset ι) (words : ι → Finset κ) (start : κ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ w x ∧ w x ≤ 1 ∧
    (0 < w x → 0 < Z k t x → ∃ c ∈ cells, Z k t x ≤ copySum j l t (words c) start x)

/-- It suffices that the list contain the labels of all prefix intervals
through the point. The implication is only needed almost everywhere, so
one can count intersections with interiors when constructing the lists. -/
theorem CopyCover.of_intervals {k j l : ℕ} {t : ℝ} {w : ℝ → ℝ}
    {cells : Finset ι} {words : ι → Finset κ} {start : κ → ℝ}
    (ht : 0 ≤ t) (allWords : Finset κ)
    (hexp : ∀ x, Z k t x = copySum j l t allWords start x)
    (hgeo : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ w x ∧ w x ≤ 1 ∧
      (0 < w x → 0 < Z k t x → ∃ c ∈ cells, ∀ i ∈ allWords,
        x ∈ Set.Icc (start i) (start i + ((4 : ℝ)^j)⁻¹) → i ∈ words c)) :
    CopyCover k j l t w cells words start := by
  classical
  filter_upwards [hgeo] with x hx
  refine ⟨hx.1, hx.2.1, fun hw hz => ?_⟩
  obtain ⟨c, hc, hlist⟩ := hx.2.2 hw hz
  refine ⟨c, hc, ?_⟩
  let active := allWords.filter (fun i => 0 < Z l t (4^j * (x - start i)))
  have hsub : active ⊆ words c := by
    intro i hi
    obtain ⟨hi', hiZ⟩ := Finset.mem_filter.mp hi
    have hpos : 0 < (4 : ℝ)^j := by positivity
    have hb := Z_pos_subset l ht hiZ
    apply hlist i hi'
    have hle := (le_div_iff₀' hpos).mpr hb.2
    rw [one_div] at hle
    exact ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp hb.1),
      by linarith only [hle]⟩
  rw [hexp]
  unfold copySum
  calc
    _ = ∑ i ∈ active, Z l t (4^j * (x - start i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi h => ?_
      exact le_antisymm (not_lt.mp fun hp => h (Finset.mem_filter.mpr ⟨hi, hp⟩))
        (Z_nonneg _ _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Z_nonneg _ _ _

/-- Geometric specialization for the actual prefix intervals of the four-corner set. -/
theorem CopyCover.of_prefix_intervals {j l : ℕ} {t : ℝ} {w : ℝ → ℝ} (ht : 0 ≤ t)
    {cells : Finset ι} {words : ι → Finset ℕ}
    (hgeo : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ w x ∧ w x ≤ 1 ∧
      (0 < w x → 0 < Z (l+j) t x → ∃ c ∈ cells, ∀ i < 4^j,
        x ∈ Set.Icc (prefixStart j i t) (prefixStart j i t + ((4 : ℝ)^j)⁻¹) → i ∈ words c)) :
    CopyCover (l+j) j l t w cells words (fun i => prefixStart j i t) := by
  apply CopyCover.of_intervals ht (Finset.range (4^j)) (Z_prefix_expansion j l t)
  simpa only [Finset.mem_range] using hgeo

/-- The weighted cost is bounded by the sum of cell costs, without a
disjointness condition on the enlarged cells. -/
theorem CopyCover.integral_le {k j l : ℕ} {t : ℝ} {w : ℝ → ℝ}
    {cells : Finset ι} {words : ι → Finset κ} {start : κ → ℝ}
    (hc : CopyCover k j l t w cells words start) :
    (∫ x, w x * Z k t x ^ 2) ≤
      ∑ c ∈ cells, ((words c).card : ℝ)^2 * ((4 : ℝ)^j)⁻¹ * energy l t := by
  have hi (c : ι) := integrable_copySum_sq j l t (words c) start
  calc
    _ ≤ ∫ x, ∑ c ∈ cells, copySum j l t (words c) start x ^ 2 := by
      apply integral_mono_of_nonneg _ (integrable_finsetSum cells fun c _ => hi c)
      · filter_upwards [hc] with x hx
        have hn : 0 ≤ ∑ c ∈ cells, copySum j l t (words c) start x ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        by_cases hw : 0 < w x
        · by_cases hz : 0 < Z k t x
          · obtain ⟨c, hmem, hle⟩ := hx.2.2 hw hz
            exact (mul_le_of_le_one_left (sq_nonneg _) hx.2.1).trans
              ((pow_le_pow_left₀ hz.le hle 2).trans
                (Finset.single_le_sum (f := fun c => copySum j l t (words c) start x ^ 2)
                  (fun _ _ => sq_nonneg _) hmem))
          · rw [le_antisymm (not_lt.mp hz) (Z_nonneg k t x)]
            simpa using hn
        · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hw) (sq_nonneg _)).trans hn
      · filter_upwards [hc] with x hx
        exact mul_nonneg hx.1 (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_finsetSum cells (fun c _ => hi c)]
      exact Finset.sum_le_sum fun c _ => copySum_energy_le j l t (words c) start

/-- Stopped-energy (5), conditional on the active-point covers, the bound
of 16V words per cell, and the total stopped length bound. The index j
here corresponds to level j+1 in the stopping rule. -/
theorem stopped_copy_energy_le {n r : ℕ} {V t : ℝ} (hV : 0 < V)
    (g : ℕ → ℝ → ℝ) {I K : ℕ → Type*}
    (cells : ∀ j, Finset (I j)) (words : ∀ j, I j → Finset (K j)) (start : ∀ j, K j → ℝ)
    (hc : ∀ j ∈ Finset.range n, CopyCover (r+j+1) (j+1) r t (g j - g (j+1))
      (cells j) (words j) (start j))
    (hm : ∀ j ∈ Finset.range n, ∀ c ∈ cells j, ((words j c).card : ℝ) ≤ 16 * V)
    (hs : (∑ j ∈ Finset.range n, ∑ _c ∈ cells j, ((4 : ℝ)^(j+1))⁻¹) ≤ 1 / V) :
    (∑ j ∈ Finset.range n, ∫ x, (g j - g (j+1)) x * Z (r+j+1) t x ^ 2) ≤
      256 * V * energy r t := by
  have he : 0 ≤ energy r t := zero_le_one.trans (energy_ge_one r t)
  calc
    _ ≤ 256 * V^2 * energy r t *
        (∑ j ∈ Finset.range n, ∑ _c ∈ cells j, ((4 : ℝ)^(j+1))⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => (hc j hj).integral_le.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hmem => ?_
      have h := pow_le_pow_left₀ (by positivity) (hm j hj c hmem) 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((4 : ℝ)^(j+1))⁻¹ by positivity)) he).trans_eq (by ring)
    _ ≤ 256 * V^2 * energy r t * (1 / V) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- Stopped-energy (6), with the terminal cover, the bound of 3V words per
active cell and the bound on the total number of word-cell incidences. -/
theorem terminal_copy_energy_le {n r : ℕ} {V t : ℝ} (hV : 0 < V)
    (g : ℕ → ℝ → ℝ) (cells : Finset ι) (words : ι → Finset κ) (start : κ → ℝ)
    (hc : CopyCover (r+n+1) n (r+1) t (g n) cells words start)
    (hm : ∀ c ∈ cells, ((words c).card : ℝ) ≤ 3 * V)
    (hs : (∑ c ∈ cells, ((words c).card : ℝ)) ≤ 2 * (4 : ℝ)^n) :
    (∫ x, g n x * Z (r+n+1) t x ^ 2) ≤ 6 * V * energy (r+1) t := by
  have he : 0 ≤ energy (r+1) t := zero_le_one.trans (energy_ge_one (r+1) t)
  refine hc.integral_le.trans ?_
  calc
    _ ≤ 3 * V * ((4 : ℝ)^n)⁻¹ * energy (r+1) t *
        (∑ c ∈ cells, ((words c).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hmem => ?_
      rw [sq]
      have h := mul_le_mul_of_nonneg_right (hm c hmem) (Nat.cast_nonneg (α := ℝ) (words c).card)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((4 : ℝ)^n)⁻¹ by positivity)) he).trans_eq (by ring)
    _ ≤ 3 * V * ((4 : ℝ)^n)⁻¹ * energy (r+1) t * (2 * (4 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp; ring


end Favard
