import Favard.TripleFreeze

/-! The conditional linear variable after freezing a finite digit snapshot. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry

def linearAt (z α r : ℝ) (u v : Tail) :=
  mixed z u.V v.V - (1-α)*mixed z u.U v.U - r*mixed z u.W v.W

def linearTailLaw (z α r : ℝ) : Measure ℝ :=
  law.map (fun ω => linearAt z α r (tail 0 ω 0) (tail 0 ω 1))

theorem measurable_streamValue_row (m : ℕ) (a : Fin 2) (b : Fin 4) :
    Measurable (fun ω : Omega => streamValue (fun i => row ω a b (i+m))) := by
  unfold streamValue Real.ofDigits
  apply Measurable.tsum
  intro n
  unfold Real.ofDigitsTerm
  exact ((measurable_of_countable (f := fun b : Bit => ((streamDigit b).val : ℝ))).comp
    (measurable_pi_apply ((a,b),n+m))).mul_const _

theorem measurable_linearTail (z α r : ℝ) :
    Measurable (fun ω => linearAt z α r (tail 0 ω 0) (tail 0 ω 1)) := by
  have hh (a : Fin 2) (b : Fin 4) := measurable_streamValue_row 0 a b
  unfold linearAt mixed tail
  fun_prop

instance (z α r : ℝ) : IsProbabilityMeasure (linearTailLaw z α r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_linearTail z α r).aemeasurable).mpr inferInstance

theorem tail_restart (j m : ℕ) (ω : Omega) (a : Fin 2) :
    tail 0 (shifted j m m ω) a = tail m ω a := by
  simp only [tail,row,shifted,lengthAt]
  norm_num [Nat.add_comm]

end Favard.TripleFreeze
