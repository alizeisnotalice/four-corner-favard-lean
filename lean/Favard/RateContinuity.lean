import Favard.AveragedEnergy
import Favard.InteriorPositive

/-! Continuity and local integrability for reciprocal finite-depth energy increments. -/

noncomputable section
open Set MeasureTheory
namespace Favard

theorem continuousOn_energyIncrement (n : ℕ) :
    ContinuousOn (energyIncrement n) (Icc (1/2 : ℝ) 1) := by
  unfold energyIncrement
  exact ((continuousOn_energy (n+1)).sub (continuousOn_energy n)).div_const 2

/-- The cost of a decrease in the energy increment, weighted by the next energy. -/
def recipCost (t : ℝ) (k : ℕ) : ℝ :=
  energy (k+1) t * max (1 / energyIncrement (k+1) t - 1 / energyIncrement k t) 0

theorem intervalIntegrable_recipCost (k : ℕ) {a b : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t => recipCost t k) volume a b := by
  have hs : Icc a b ⊆ Icc (1/2 : ℝ) 1 := Icc_subset_Icc ha.le hb
  have hg (j : ℕ) : ContinuousOn (fun t => 1 / energyIncrement j t) (Icc a b) :=
    continuousOn_const.div ((continuousOn_energyIncrement j).mono hs)
      (fun _ ht => (energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).ne')
  unfold recipCost
  exact (((continuousOn_energy (k+1)).mono hs).mul
    (((hg (k+1)).sub (hg k)).sup continuousOn_const)).intervalIntegrable_of_Icc hab

theorem intervalIntegrable_recipTilt {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / ((t-1/2)/(1+t))) volume a b := by
  have hden : ∀ t ∈ Icc a b, 0 < 1 + t := fun t ht => by linarith [ha.trans_le ht.1]
  have htilt : ContinuousOn (fun t : ℝ => (t-1/2)/(1+t)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id)
      (fun t ht => (hden t ht).ne')
  exact (continuousOn_const.div htilt (fun t ht =>
    (div_pos (sub_pos.mpr (ha.trans_le ht.1)) (hden t ht)).ne')).intervalIntegrable_of_Icc hab

end Favard
