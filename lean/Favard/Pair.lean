import Favard.Tiles

/-! The overlap of a tile with a reflected tile is a closed interval,
possibly empty. Its length depends continuously on the slope. -/

noncomputable section
open MeasureTheory Set
namespace Favard

private theorem interval_mul_reflect (a b w c : ℝ) :
    (fun x : ℝ => (Icc a (a+w)).indicator (fun _ => (1 : ℝ)) x *
      (Icc b (b+w)).indicator (fun _ => (1 : ℝ)) (c-x)) =
    (Icc (max a (c-b-w)) (min (a+w) (c-b))).indicator (fun _ => (1 : ℝ)) := by
  funext x
  have h : x ∈ Icc (max a (c-b-w)) (min (a+w) (c-b)) ↔
      x ∈ Icc a (a+w) ∧ c-x ∈ Icc b (b+w) := by
    simp only [mem_Icc, max_le_iff, le_min_iff]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
  simp only [Set.indicator, h, ite_and, ite_mul, one_mul, zero_mul]

theorem tilePair_eq (M i j : ℕ) (d e t : ℝ) :
    tilePair M i j d e t =
      max (min (tileStart M i d t + 1/(M:ℝ)) (4*tilt t - tileStart M j e t) -
        max (tileStart M i d t) (4*tilt t - tileStart M j e t - 1/(M:ℝ))) 0 := by
  unfold tilePair tile
  rw [interval_mul_reflect, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    smul_eq_mul, mul_one]

theorem continuousOn_tilePair (M i j : ℕ) (d e : ℝ) :
    ContinuousOn (tilePair M i j d e) (Icc (1/2) 1) := by
  have ht : ContinuousOn tilt (Icc (1/2) 1) := by
    unfold tilt
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id)
      (fun t h => by change (1 : ℝ) + t ≠ 0; linarith [h.1])
  have hs (k : ℕ) (u : ℝ) : ContinuousOn (tileStart M k u) (Icc (1/2) 1) :=
    continuousOn_const.add (continuousOn_const.mul ht)
  have hr : ContinuousOn (fun t => 4*tilt t - tileStart M j e t) (Icc (1/2) 1) :=
    (continuousOn_const.mul ht).sub (hs j e)
  conv => lhs; ext t; rw [tilePair_eq]
  exact ((((hs i d).add continuousOn_const).inf hr).sub
    ((hs i d).sup (hr.sub continuousOn_const))).sup continuousOn_const

theorem collision_eq_sum {n : ℕ} {d : ℕ → ℝ} (hd : HasTiles n d) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    (∫ x : ℝ, Z n t x * Z n t (4*tilt t - x)) =
      ∑ i ∈ Finset.range (4^n), ∑ j ∈ Finset.range (4^n), tilePair (4^n) i j (d i) (d j) t := by
  have hint (i j : ℕ) : Integrable (fun x : ℝ =>
      tile (4^n) i (d i) t x * tile (4^n) j (d j) t (4*tilt t - x)) := by
    unfold tile
    rw [interval_mul_reflect, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  simp_rw [hd.2.2 t hl hu, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ (fun j _ => hint i j)
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hint i j)

end Favard
