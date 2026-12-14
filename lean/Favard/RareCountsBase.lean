import Favard.RareCountsGeometry

/-! A reflection-symmetric representative of the actual unsigned change count.
Closed intervals affect only finitely many spatial endpoints at each slope. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def rarePulseSet (p : ℝ) : Set ℝ :=
  Icc (1/2-p/2) (1/2+p/2) ∪ Icc (1/4) (1/4+p/2) ∪ Icc (3/4-p/2) (3/4)

def rareSet (mark : Bool) (p : ℝ) : Set ℝ :=
  if mark then rarePulseSet p else Icc 0 1

def rareBase (mark : Bool) (p : ℝ) := (rareSet mark p).indicator (fun _ => (1:ℝ))

def rareCount (mark : Bool) (n : ℕ) (t : ℝ) := (fourCopies t)^[n] (rareBase mark (tilt t))

theorem rareCount_succ (mark : Bool) (n : ℕ) (t : ℝ) :
    rareCount mark (n+1) t = fourCopies t (rareCount mark n t) := Function.iterate_succ_apply' ..

theorem rareCount_false (n : ℕ) (t : ℝ) : rareCount false n t = Z n t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rareCount_succ,ih]; rfl

theorem rareSet_measurable (mark : Bool) (p : ℝ) : MeasurableSet (rareSet mark p) := by
  cases mark <;> simp [rareSet,rarePulseSet, measurableSet_Icc]

theorem rareSet_subset (mark : Bool) {p : ℝ} (_hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    rareSet mark p ⊆ Icc (0:ℝ) 1 := by
  cases mark with
  | false => exact Subset.rfl
  | true =>
    rintro x ((⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) | ⟨h₁,h₂⟩) <;> constructor <;> linarith

theorem rareCount_integrable (mark : Bool) (n : ℕ) (t : ℝ) : Integrable (rareCount mark n t) := by
  induction n with
  | zero =>
    apply (integrable_indicator_iff (rareSet_measurable _ _)).mpr
    apply integrableOn_const (C := (1:ℝ)) (by
      cases mark <;> simp [rareSet,rarePulseSet])
  | succ n ih => rw [rareCount_succ]; exact integrable_fourCopies ih t

theorem rareCount_nonneg (mark : Bool) (n : ℕ) (t x : ℝ) : 0 ≤ rareCount mark n t x := by
  induction n generalizing x with
  | zero => exact indicator_nonneg (fun _ _ => zero_le_one) _
  | succ n ih =>
    rw [rareCount_succ,fourCopies]
    exact add_nonneg (add_nonneg (add_nonneg (ih _) (ih _)) (ih _)) (ih _)

theorem rareCount_le_Z (mark : Bool) (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (x : ℝ) :
    rareCount mark n t x ≤ Z n t x := by
  induction n generalizing x with
  | zero =>
    have hden : 0 < 1+t := by linarith
    have hs := rareSet_subset mark (div_nonneg (sub_nonneg.mpr hl) hden.le)
      (show tilt t ≤ 1/4 from (div_le_iff₀ hden).mpr (by linarith))
    change (rareSet mark (tilt t)).indicator (fun _ => (1:ℝ)) x ≤ (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x
    by_cases h : x ∈ rareSet mark (tilt t)
    · simp only [indicator_of_mem h,indicator_of_mem (hs h),le_refl]
    · rw [indicator_of_notMem h]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  | succ n ih =>
    rw [rareCount_succ,Z_succ,fourCopies]
    exact add_le_add (add_le_add (add_le_add (ih _) (ih _)) (ih _)) (ih _)

theorem rareCount_off_unit (mark : Bool) (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : rareCount mark n t x = 0 := by
  have hn : Z n t x ≤ 0 := not_lt.mp (fun h => hx (Z_pos_subset n (by linarith : 0 ≤ t) h))
  exact le_antisymm ((rareCount_le_Z _ _ hl hu x).trans hn) (rareCount_nonneg ..)

theorem rareCount_reflect (mark : Bool) (n : ℕ) (t x : ℝ) :
    rareCount mark n t (1-x) = rareCount mark n t x := by
  induction n generalizing x with
  | zero =>
    have hreflect (y : ℝ) (hy : y ∈ rareSet mark (tilt t)) : 1-y ∈ rareSet mark (tilt t) := by
      cases mark
      · exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
      · rcases hy with (hy|hy)|hy
        · exact Or.inl (Or.inl ⟨by linarith only [hy.2],by linarith only [hy.1]⟩)
        · exact Or.inr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
        · exact Or.inl (Or.inr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩)
    have he : 1-x ∈ rareSet mark (tilt t) ↔ x ∈ rareSet mark (tilt t) := by
      refine ⟨fun h => ?_, hreflect x⟩
      rw [← sub_sub_cancel 1 x]
      exact hreflect (1-x) h
    change (rareSet mark (tilt t)).indicator (fun _ => (1:ℝ)) (1-x) = (rareSet mark (tilt t)).indicator (fun _ => (1:ℝ)) x
    by_cases h : x ∈ rareSet mark (tilt t)
    · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]
  | succ n ih =>
    rw [rareCount_succ]
    unfold fourCopies
    rw [show 4*(1-x)-normShift t = 1-(4*x-(3-normShift t)) by ring,
      show 4*(1-x)-(3-normShift t) = 1-(4*x-normShift t) by ring,
      show 4*(1-x)-3 = 1-4*x by ring,show 4*(1-x) = 1-(4*x-3) by ring,ih,ih,ih,ih]
    ring

private theorem rare_blocks (M d : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (M*d), f a =
      ∑ b ∈ Finset.range d, ∑ i ∈ Finset.range M, f (i + M*b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_comm (M*d)]

theorem fourCopies_prefix_sum (f : ℝ → ℝ) (k : ℕ) (t x : ℝ) :
    ((fourCopies t)^[k] f) x = ∑ i ∈ Finset.range (4^k),
      f ((4:ℝ)^k * (x-prefixStart k i t)) := by
  induction k generalizing x with
  | zero => simp [prefixStart]
  | succ k ih =>
    let M := 4^k
    have hM : 0 < M := by dsimp [M]; positivity
    have hb (b : ℕ) :
        (∑ i ∈ Finset.range M, f ((4 : ℝ)^(k+1) * (x-prefixStart (k+1) (i+M*b) t))) =
          ((fourCopies t)^[k] f) (4*x-prefixShift b t) := by
      rw [ih]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      change f (_ * (x - (prefixStart k ((i+M*b) % M) t +
        prefixShift ((i+M*b) / M) t) / 4)) = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi', Nat.add_mul_div_left _ _ hM,
        Nat.div_eq_of_lt hi', zero_add, pow_succ]
      congr 1
      ring
    rw [show (4:ℕ)^(k+1) = M*4 from pow_succ _ _, rare_blocks]
    simp_rw [hb]
    rw [Function.iterate_succ_apply',fourCopies]
    norm_num [Finset.sum_range_succ, prefixShift]

theorem rareCount_prefix (mark : Bool) (k : ℕ) (t x : ℝ) :
    rareCount mark k t x = ∑ i ∈ Finset.range (4^k),
      rareBase mark (tilt t) (4^k * (x-prefixStart k i t)) :=
  fourCopies_prefix_sum _ k t x

theorem changeCounts_prefix (k : ℕ) (t x : ℝ) :
    changeBirths k t x + changeDeaths k t x =
      ∑ i ∈ Finset.range (4^k), (birthPulse (tilt t) ((4:ℝ)^k * (x-prefixStart k i t)) +
        deathPulse (tilt t) ((4:ℝ)^k * (x-prefixStart k i t))) := by
  unfold changeBirths changeDeaths
  simp only [fourCopies_prefix_sum,Finset.sum_add_distrib]

theorem sum_factorial_eq_distinct {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (hi : ∀ i, f i = 0 ∨ f i = 1) :
    (∑ i ∈ S, f i) * ((∑ j ∈ S, f j) - 1) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hmem
  rcases hi i with h | h
  · simp [h]
  · rw [h, one_mul]
    simp_rw [one_mul]
    have he := Finset.sum_erase_add S f hmem
    rw [h] at he
    linarith only [he]

/-- The factorial count is the sum of the ordered distinct-word products at a fixed point. -/
theorem rareCount_factorial_eq_distinct (mark : Bool) (k : ℕ) (t x : ℝ) :
    rareCount mark k t x * (rareCount mark k t x - 1) =
      ∑ i ∈ Finset.range (4^k), ∑ j ∈ (Finset.range (4^k)).erase i,
        rareBase mark (tilt t) ((4:ℝ)^k * (x-prefixStart k i t)) *
          rareBase mark (tilt t) ((4:ℝ)^k * (x-prefixStart k j t)) := by
  classical
  rw [rareCount_prefix]
  apply sum_factorial_eq_distinct
  intro i
  unfold rareBase
  by_cases h : ((4:ℝ)^k * (x-prefixStart k i t)) ∈ rareSet mark (tilt t)
  · exact Or.inr (indicator_of_mem h _)
  · exact Or.inl (indicator_of_notMem h _)

theorem positivePulse_zero_or_one {p : ℝ} (hp : p ≤ 1/4) (x : ℝ) :
    birthPulse p x + deathPulse p x = 0 ∨ birthPulse p x + deathPulse p x = 1 := by
  unfold birthPulse deathPulse changeBand
  by_cases hb : x ∈ Ioc (1/2-p/2) (1/2+p/2)
  · have hd : x ∉ Ioc (1/4) (1/4+p/2) := fun h => by linarith only [hb.1,h.2,hp]
    have he : x ∉ Ioc (3/4-p/2) (3/4) := fun h => by linarith only [hb.2,h.1,hp]
    exact Or.inr (by rw [indicator_of_mem hb,indicator_of_notMem hd,indicator_of_notMem he,add_zero,add_zero])
  rw [indicator_of_notMem hb,zero_add]
  by_cases hd : x ∈ Ioc (1/4) (1/4+p/2)
  · have he : x ∉ Ioc (3/4-p/2) (3/4) := fun h => by linarith only [hd.2,h.1,hp]
    exact Or.inr (by rw [indicator_of_mem hd,indicator_of_notMem he,add_zero])
  rw [indicator_of_notMem hd,zero_add]
  by_cases he : x ∈ Ioc (3/4-p/2) (3/4)
  · exact Or.inr (indicator_of_mem he _)
  · exact Or.inl (indicator_of_notMem he _)

theorem changeCounts_factorial_eq_distinct (k : ℕ) (t x : ℝ) (ht : tilt t ≤ 1/4) :
    let f i := birthPulse (tilt t) ((4:ℝ)^k * (x-prefixStart k i t)) +
      deathPulse (tilt t) ((4:ℝ)^k * (x-prefixStart k i t))
    (changeBirths k t x + changeDeaths k t x) *
        (changeBirths k t x + changeDeaths k t x - 1) =
      ∑ i ∈ Finset.range (4^k), ∑ j ∈ (Finset.range (4^k)).erase i, f i * f j := by
  dsimp only
  rw [changeCounts_prefix]
  exact sum_factorial_eq_distinct _ _ (fun _ => positivePulse_zero_or_one ht _)

theorem rareCount_factorial_nonneg (mark : Bool) (n : ℕ) (t x : ℝ) :
    0 ≤ rareCount mark n t x * (rareCount mark n t x - 1) := by
  rw [rareCount_factorial_eq_distinct]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem rare_affine_ae (c : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    (fun x : ℝ => f (4*x-c)) =ᵐ[volume] fun x => g (4*x-c) := by
  have h₁ : QuasiMeasurePreserving (fun x : ℝ => x-c) volume volume :=
    (measurePreserving_sub_right volume c).quasiMeasurePreserving
  have h₂ := Measure.quasiMeasurePreserving_smul (E := ℝ) volume (by norm_num : (4:ℝ) ≠ 0)
  have hh : ∀ᵐ y : ℝ, f (y-c) = g (y-c) := h₁.tendsto_ae.eventually (p := fun z : ℝ => f z = g z) h
  exact h₂.tendsto_ae.eventually (p := fun y : ℝ => f (y-c) = g (y-c)) hh

private theorem rare_affine_add_ae (t : ℝ) {f g h : ℝ → ℝ}
    (he : f =ᵐ[volume] fun x => g x + h x) :
    fourCopies t f =ᵐ[volume] fun x => fourCopies t g x + fourCopies t h x := by
  filter_upwards [rare_affine_ae 0 he, rare_affine_ae (normShift t) he,
    rare_affine_ae (3-normShift t) he, rare_affine_ae 3 he] with x h₀ h₁ h₂ h₃
  simp only [sub_zero] at h₀
  unfold fourCopies
  rw [h₀,h₁,h₂,h₃]
  ring

private theorem rareBase_true_ae {p : ℝ} (hp' : p ≤ 1/4) :
    rareBase true p =ᵐ[volume] fun x => birthPulse p x + deathPulse p x := by
  filter_upwards [volume.ae_ne (1/2-p/2),volume.ae_ne (1/4:ℝ),volume.ae_ne (3/4-p/2)] with x h₁ h₂ h₃
  change (rarePulseSet p).indicator (fun _ => (1:ℝ)) x = birthPulse p x + deathPulse p x
  simp only [rarePulseSet,birthPulse,deathPulse,changeBand,Set.indicator,mem_union,mem_Icc,mem_Ioc]
  have hl₁ : (1/2-p/2 < x) ↔ (1/2-p/2 ≤ x) :=
    ⟨le_of_lt, fun h => lt_of_le_of_ne h h₁.symm⟩
  have hl₂ : (1/4 < x) ↔ (1/4 ≤ x) :=
    ⟨le_of_lt, fun h => lt_of_le_of_ne h h₂.symm⟩
  have hl₃ : (3/4-p/2 < x) ↔ (3/4-p/2 ≤ x) :=
    ⟨le_of_lt, fun h => lt_of_le_of_ne h h₃.symm⟩
  simp only [hl₁,hl₂,hl₃]
  by_cases hb : 1/2-p/2 ≤ x ∧ x ≤ 1/2+p/2
  · have hd : ¬(1/4 ≤ x ∧ x ≤ 1/4+p/2) := fun hd => by linarith only [(hl₁.mpr hb.1),hd.2,hp']
    have he : ¬(3/4-p/2 ≤ x ∧ x ≤ 3/4) := fun he => by linarith only [hb.2,(hl₃.mpr he.1),hp']
    -- Equality of two of these closed bands can occur at p=1/4 only on an endpoint.
    simp only [hb,hd,he,or_false,ite_false,add_zero]
  by_cases hd : 1/4 ≤ x ∧ x ≤ 1/4+p/2
  · have he : ¬(3/4-p/2 ≤ x ∧ x ≤ 3/4) := fun he => by linarith only [hd.2,he.1,hp']
    simp only [hb,hd,he,or_false,false_or,ite_false,zero_add,add_zero]
  by_cases he : 3/4-p/2 ≤ x ∧ x ≤ 3/4 <;> simp only [hb,hd,he,or_false,false_or,ite_false,zero_add,add_zero]

theorem rareCount_eq_changes (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    rareCount true n t =ᵐ[volume] fun x => changeBirths n t x + changeDeaths n t x := by
  have hden : 0 < 1+t := by linarith
  have hp' : tilt t ≤ 1/4 := (div_le_iff₀ hden).mpr (by linarith)
  induction n with
  | zero => exact rareBase_true_ae hp'
  | succ n ih =>
    have hb : changeBirths (n+1) t = fourCopies t (changeBirths n t) :=
      Function.iterate_succ_apply' ..
    have hd : changeDeaths (n+1) t = fourCopies t (changeDeaths n t) :=
      Function.iterate_succ_apply' ..
    rw [rareCount_succ,hb,hd]
    exact rare_affine_add_ae t (f := rareCount true n t) (g := changeBirths n t)
      (h := changeDeaths n t) ih

theorem integral_rareCount_true (n : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (∫ x, rareCount true n t x) = 2*tilt t := by
  have hi (k : ℕ) {f : ℝ → ℝ} (hf : Integrable f) : Integrable ((fourCopies t)^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact integrable_fourCopies ih t
  have hb : Integrable (changeBirths n t) := hi n (integrable_changeBand _ _)
  have hd : Integrable (changeDeaths n t) := hi n ((integrable_changeBand _ _).add (integrable_changeBand _ _))
  rw [integral_congr_ae (rareCount_eq_changes _ hl hu),
    integral_add hb hd,
    integral_changeBirths _ hl, integral_changeDeaths _ hl]; ring

end Favard
