import Favard.Basic

/-! Continuity of the length of a finite-stage projection.
The one-dimensional pieces have continuously moving endpoints. Inclusion-exclusion
also works when pieces merge or collapse, by tracking intersections with intervals. -/

noncomputable section
open MeasureTheory Set
open scoped Pointwise

namespace Favard

private abbrev Param := ℝ × ℝ

/-- A finite union of nonempty closed intervals with continuous endpoints. -/
private inductive Moving : (Param → Set ℝ) → Prop
  | interval {a b : Param → ℝ} (ha : Continuous a) (hb : Continuous b)
      (hab : ∀ p, a p ≤ b p) : Moving (fun p => Icc (a p) (b p))
  | union {s t : Param → Set ℝ} (hs : Moving s) (ht : Moving t) :
      Moving (fun p => s p ∪ t p)

/-- The Minkowski sum of two such families has the same form. -/
private theorem Moving.add {s t : Param → Set ℝ} (hs : Moving s) (ht : Moving t) :
    Moving (fun p => s p + t p) := by
  induction hs with
  | @interval a b ha hb hab =>
    induction ht with
    | @interval c d hc hd hcd =>
      simp only [Icc_add_Icc (hab _) (hcd _)]
      exact .interval (ha.add hc) (hb.add hd) (fun p => add_le_add (hab p) (hcd p))
    | union _ _ ih ik =>
      simp only [Set.add_union]
      exact .union ih ik
  | union _ _ ih ik =>
    simp only [Set.union_add]
    exact .union ih ik

private theorem moving_cantor (n : ℕ) {a b : Param → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Moving (fun p => (fun x => a p * x + b p) '' cantor n) := by
  induction n generalizing a b with
  | zero =>
    have h (p : Param) : (fun x => a p * x + b p) '' cantor 0 =
        Icc ((0 ⊓ a p) + b p) ((0 ⊔ a p) + b p) := by
      rw [cantor, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← image_image (fun x => x + b p) (fun x => a p * x), image_const_mul_uIcc,
        mul_zero, mul_one, uIcc, image_add_const_Icc]
    simp only [h]
    exact .interval ((continuous_const.inf ha).add hb) ((continuous_const.sup ha).add hb)
      (fun _ => add_le_add_left inf_le_sup _)
  | succ n ih =>
    have piece (d : ℝ) :
        Moving (fun p => (fun x => a p * ((x + d) / 4) + b p) '' cantor n) := by
      have e (p : Param) (x : ℝ) :
          a p * ((x + d) / 4) + b p = a p / 4 * x + (a p * d / 4 + b p) := by ring
      simp only [e]
      exact ih (ha.div_const 4) (((ha.mul continuous_const).div_const 4).add hb)
    simp only [cantor, image_union, image_image]
    exact .union (by simpa only [add_zero] using piece 0) (piece 3)

private theorem moving_projected (n : ℕ) :
    Moving (fun p => projected n p.1 p.2) := by
  have h (p : Param) : projected n p.1 p.2 =
      (fun x => p.1 * x) '' cantor n + (fun y => p.2 * y) '' cantor n := by
    rw [← Set.image2_add, Set.image2_image_left, Set.image2_image_right]
    exact Set.image_prod (fun x y => p.1 * x + p.2 * y)
  simp only [h]
  apply Moving.add
  · simpa only [add_zero] using moving_cantor n continuous_fst (continuous_const (y := (0 : ℝ)))
  · simpa only [add_zero] using moving_cantor n continuous_snd (continuous_const (y := (0 : ℝ)))

/-- We track the length after clipping by any moving closed interval, including
intervals whose left endpoint may cross their right endpoint. -/
private structure RegularLength (s : Param → Set ℝ) : Prop where
  compact : ∀ p, IsCompact (s p)
  cont : Continuous (fun p => volume.real (s p))
  clip : ∀ {a b : Param → ℝ}, Continuous a → Continuous b →
    Continuous (fun p => volume.real (s p ∩ Icc (a p) (b p)))

private theorem continuous_insert_interval {s : Param → Set ℝ} {a b : Param → ℝ}
    (hs : ∀ p, IsCompact (s p)) (hc : Continuous (fun p => volume.real (s p)))
    (ha : Continuous a) (hb : Continuous b)
    (hi : Continuous (fun p => volume.real (s p ∩ Icc (a p) (b p)))) :
    Continuous (fun p => volume.real (s p ∪ Icc (a p) (b p))) := by
  have e (p : Param) : volume.real (s p ∪ Icc (a p) (b p)) =
      volume.real (s p) + max (b p - a p) 0 - volume.real (s p ∩ Icc (a p) (b p)) := by
    rw [← Real.volume_real_Icc, eq_sub_iff_add_eq]
    exact measureReal_union_add_inter measurableSet_Icc (hs p).measure_lt_top.ne
      isCompact_Icc.measure_lt_top.ne
  simp only [e]
  exact (hc.add ((hb.sub ha).max continuous_const)).sub hi

private theorem RegularLength.insert {s : Param → Set ℝ} (hs : RegularLength s)
    {a b : Param → ℝ} (ha : Continuous a) (hb : Continuous b) :
    RegularLength (fun p => s p ∪ Icc (a p) (b p)) := by
  refine ⟨fun p => (hs.compact p).union isCompact_Icc,
    continuous_insert_interval hs.compact hs.cont ha hb (hs.clip ha hb), ?_⟩
  intro c d hc hd
  simp only [union_inter_distrib_right, Icc_inter_Icc]
  apply continuous_insert_interval (fun p => (hs.compact p).inter_right isClosed_Icc)
    (hs.clip hc hd) (ha.sup hc) (hb.inf hd)
  simp only [inter_assoc, Icc_inter_Icc]
  exact hs.clip (hc.sup (ha.sup hc)) (hd.inf (hb.inf hd))

private theorem Moving.append {t : Param → Set ℝ} (ht : Moving t) :
    ∀ {s : Param → Set ℝ}, RegularLength s → RegularLength (fun p => s p ∪ t p) := by
  induction ht with
  | interval ha hb _ =>
    intro s hs
    exact hs.insert ha hb
  | union _ _ ih ik =>
    intro s hs
    simp only [← union_assoc]
    exact ik (ih hs)

/-- Joint continuity holds for all projection coefficients, even at the origin. -/
theorem continuous_projLength (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => projLength n p.1 p.2) := by
  have hempty : RegularLength (fun _ => ∅) := by
    refine ⟨fun _ => isCompact_empty, continuous_const, ?_⟩
    intro a b _ _
    simp only [empty_inter]
    exact continuous_const
  have h := (moving_projected n).append hempty
  simp only [empty_union] at h
  exact h.cont

end Favard
