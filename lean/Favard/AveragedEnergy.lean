import Favard.Address
import Favard.PairBound
import Favard.PairCount
import Favard.Collision

/-!
A finite alternative to the two-variable area formula for the lower bound.
Each ordered pair of tiles can meet on only a short slope interval.
Near the tiling slope the number of candidate pairs decreases quadratically.
-/
noncomputable section
open Set MeasureTheory
namespace Favard

private def pairTotal (n : ℕ) (d : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (4^n), ∑ j ∈ Finset.range (4^n), tilePair (4^n) i j (d i) (d j) t

private theorem continuous_pairTotal (n : ℕ) (d : ℕ → ℝ) :
    ContinuousOn (pairTotal n d) (Icc (1/2) 1) := by
  unfold pairTotal
  exact continuousOn_finsetSum _ (fun i _ =>
    continuousOn_finsetSum _ (fun j _ => continuousOn_tilePair _ _ _ _ _))

private theorem pair_recurrence {n : ℕ} {d : ℕ → ℝ} (hd : HasTiles n d) :
    EqOn (energy (n+1)) (fun t => energy n t + 1/2 * pairTotal n d t) (Icc (1/2) 1) := by
  intro t ht
  rw [energy_succ n ht.1 ht.2]
  exact congrArg (fun y : ℝ => energy n t + 1/2 * y) (collision_eq_sum hd ht.1 ht.2)

theorem continuousOn_energy (n : ℕ) : ContinuousOn (energy n) (Icc (1/2) 1) := by
  induction n with
  | zero =>
    exact (continuousOn_const (c := (1:ℝ))).congr (fun t _ => energy_zero t)
  | succ n ih =>
    obtain ⟨d, hd⟩ := exists_tiles n
    exact (ih.add (continuousOn_const.mul (continuous_pairTotal n d))).congr
      (pair_recurrence hd)

theorem energy_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (energy n) volume (1/2 : ℝ) 1 :=
  (continuousOn_energy n).intervalIntegrable_of_Icc (by norm_num)

private theorem pairTotal_bound {n : ℕ} {d : ℕ → ℝ} (hd : HasTiles n d)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    (∫ t in (1/2+a/2)..(1/2+a), pairTotal n d t) ≤ 784 * a^2 := by
  have hs : Icc (1/2+a/2) (1/2+a) ⊆ Icc (1/2) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hM : 0 < (4:ℕ)^n := by positivity
  let f (i j : ℕ) := tilePair (4^n) i j (d i) (d j)
  have hi (i j : ℕ) : IntervalIntegrable (f i j) volume (1/2+a/2) (1/2+a) :=
    ((continuousOn_tilePair _ _ _ _ _).mono hs).intervalIntegrable_of_Icc (by linarith)
  let g (i : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (4^n), f i j t
  have hg (i : ℕ) : IntervalIntegrable (g i) volume (1/2+a/2) (1/2+a) :=
    (continuousOn_finsetSum _ (fun j _ =>
      (continuousOn_tilePair _ _ _ _ _).mono hs)).intervalIntegrable_of_Icc (by linarith)
  change (∫ t in (1/2+a/2)..(1/2+a), ∑ i ∈ Finset.range (4^n), g i t) ≤ _
  rw [intervalIntegral.integral_finsetSum (f := g) (fun i _ => hg i)]
  have hsplit (i : ℕ) : (∫ t in (1/2+a/2)..(1/2+a), g i t) =
      ∑ j ∈ Finset.range (4^n), ∫ t in (1/2+a/2)..(1/2+a), f i j t :=
    intervalIntegral.integral_finsetSum (f := f i) (fun j _ => hi i j)
  simp_rw [hsplit]
  refine pair_sum_bound hM ha (fun i j => ∫ t in (1/2+a/2)..(1/2+a), f i j t) ?_ ?_
  · intro i hi' j hj'
    exact integral_tilePair_le hM (hd.1 i hi') (hd.1 j hj')
      (hd.2.1 i hi') (hd.2.1 j hj') ha ha'
  · intro i hi' j hj' hfar
    exact integral_tilePair_eq_zero hM (hd.1 i hi') (hd.1 j hj') ha ha' hfar

theorem shell_energy_bound (n : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) :
    (∫ t in (1/2+a/2)..(1/2+a), energy n t) ≤ a / 2 + 392 * n * a^2 := by
  have hs : Icc (1/2+a/2) (1/2+a) ⊆ Icc (1/2) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hab : 1/2+a/2 ≤ 1/2+a := by linarith
  induction n with
  | zero =>
    simp only [energy_zero, intervalIntegral.integral_const, smul_eq_mul, Nat.cast_zero]
    linarith
  | succ n ih =>
    obtain ⟨d, hd⟩ := exists_tiles n
    have hp : IntervalIntegrable (pairTotal n d) volume (1/2+a/2) (1/2+a) := ((continuous_pairTotal n d).mono hs).intervalIntegrable_of_Icc hab
    have he : IntervalIntegrable (energy n) volume (1/2+a/2) (1/2+a) := ((continuousOn_energy n).mono hs).intervalIntegrable_of_Icc hab
    have hEq := (pair_recurrence hd).mono hs
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact hEq :
      EqOn (energy (n+1)) (fun t => energy n t + 1/2 * pairTotal n d t)
        (uIcc (1/2+a/2) (1/2+a))), intervalIntegral.integral_add he (hp.const_mul _),
        intervalIntegral.integral_const_mul, Nat.cast_succ]
    linarith [pairTotal_bound hd ha ha']

end Favard
