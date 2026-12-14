import Favard.TripleFreeze
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Exact uniform marginal of the eight finite word strings embedded in the
infinite product, and quantitative comparison with the infinite continuations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry TriplePatterns

def finiteAxis (j s : ℕ) (ω : Omega) (a : Fin 2) : AxisDigits j s :=
  (rowWord j ω a 0,rowWord s ω a 1,rowWord s ω a 2,rowWord (j+1+s) ω a 3)

def realization (j s : ℕ) (ω : Omega) : Pattern j s := (finiteAxis j s ω 0,finiteAxis j s ω 1)

private def decodeAxis (j s : ℕ) (u : Snapshot j s (j+1+s)) (a : Fin 2) : AxisDigits j s :=
  (readRow u a 0,readRow u a 1,readRow u a 2,readRow u a 3)

private def atWord {n : ℕ} (v : Bits n) (i : ℕ) : Bit :=
  if h : i<n then v.get ⟨i,h⟩ else 0

private def enc {j s : ℕ} (p : Pattern j s) : Snapshot j s (j+1+s) :=
  fun ⟨(a,b),i⟩ =>
    let d := if a=0 then p.1 else p.2
    if b=0 then atWord d.1 i.val else if b=1 then atWord d.2.1 i.val
    else if b=2 then atWord d.2.2.1 i.val else atWord d.2.2.2 i.val

def snapshotEquiv (j s : ℕ) : Snapshot j s (j+1+s) ≃ Pattern j s where
  toFun u := (decodeAxis j s u 0,decodeAxis j s u 1)
  invFun := enc
  left_inv u := by
    funext ⟨⟨a,b⟩,i⟩
    fin_cases a <;> fin_cases b <;> have hi := i.isLt <;>
      simp [lengthAt] at hi <;> simp [enc,decodeAxis,atWord,readRow,hi] <;> exact List.Vector.get_ofFn _ _
  right_inv p := by
    obtain ⟨⟨P,U,V,W⟩,P',U',V',W'⟩ := p
    simp [decodeAxis,readRow,enc,atWord,lengthAt,List.Vector.ofFn_get,Fin.is_lt]

theorem realization_eq (j s : ℕ) (ω : Omega) :
    snapshotEquiv j s (snapshot j s (j+1+s) ω) = realization j s ω := rfl

/-- The expectation over infinite addresses coincides with the uniform average over
patterns, including the longer W rows. -/
theorem integral_realization (j s : ℕ) (f : Pattern j s → ℝ) :
    (∫ ω, f (realization j s ω) ∂law) =
      (Fintype.card (Pattern j s) : ℝ)⁻¹ * ∑ w : Pattern j s, f w := by
  let e := snapshotEquiv j s
  let F := fun u => f (e u)
  have hM : Measurable F := measurable_of_countable _
  change (∫ ω, F (snapshot j s (j+1+s) ω) ∂law) = _
  rw [← integral_map_of_stronglyMeasurable (measurable_snapshot ..) hM.stronglyMeasurable,
    law_snapshot,integral_fintype .of_finite]
  simp only [Measure.real,uniformOn_univ,Measure.count_singleton,
    smul_eq_mul,one_div,ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum]
  rw [Fintype.card_congr e]
  exact congrArg _ (e.sum_comp f)

private theorem streamPrefix_take (n l : ℕ) (w : ℕ → Bit) :
    (streamPrefix (n+l) w).take n = streamPrefix n w := by
  induction n generalizing w with
  | zero => simp [streamPrefix]
  | succ n ih =>
    rw [Nat.succ_add,streamPrefix,streamPrefix,List.take_succ_cons,ih]

theorem finite_star (j s : ℕ) (ω : Omega) (a : Fin 2) :
    frozen s (finiteAxis j s ω a) = star j s ω a := by
  simp only [frozen,finiteAxis,star,prefix_val]
  rw [Nat.add_comm (j+1) s,streamPrefix_take]
  simp [List.take_of_length_le,streamPrefix_length]

theorem finite_infinite_closeness (j s : ℕ) (ω : Omega) :
    let w := realization j s ω
    let g := kernelScale (j+1)
    let q := kernelScale s
    |height j ω-H g (digitAxis w.1) (digitAxis w.2)| ≤ 22*q ∧
    |center j ω-zZero g (digitAxis w.1) (digitAxis w.2)| ≤ 2*q := by
  let v := realization j s ω
  let g := kernelScale (j+1)
  let q := kernelScale s
  let Y := firstVariation g (star j s ω 0) (star j s ω 1)
    (continuation s v.1) (continuation s v.2)
  have h := finite_linearization (le_refl s) v
  simp only [v,realization,finite_star] at h
  have hY : |Y| ≤ 5 := variation_bound (scale_bounds j).1 (scale_bounds j).2
    (star_admissible j s ω 0) (star_admissible j s ω 1)
    (finite_freezing (le_refl s) v.1).2.1 (finite_freezing (le_refl s) v.2).2.1
  have hq : 0 < q := kernelScale_pos s
  have hq' : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hf : |H g (digitAxis v.1) (digitAxis v.2)-starHeight j s ω| ≤ 11*q := by
    let hdiff := H g (digitAxis v.1) (digitAxis v.2)-starHeight j s ω
    calc
      _ ≤ |hdiff-q*Y|+|q*Y| := by simpa [hdiff] using abs_sub_le hdiff (q*Y) 0
      _ ≤ 6*q^2+q*5 := by rw [abs_mul,abs_of_pos hq]; exact add_le_add h.1 (mul_le_mul_of_nonneg_left hY hq.le)
      _ ≤ _ := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
  constructor
  · refine (abs_sub_le _ (starHeight j s ω) _).trans ?_
    rw [abs_sub_comm (starHeight ..)]
    linarith only [height_variation j s ω,hf]
  · refine (abs_sub_le _ (starCenter j s ω) _).trans ?_
    rw [abs_sub_comm (starCenter ..)]
    have hh : |zZero g (digitAxis v.1) (digitAxis v.2)-starCenter j s ω| ≤ q := h.2.1
    linarith only [(linearization j s ω).2,hh]

end Favard.TripleFreeze
