import Favard.LaggedRunPositiveJensen
import Favard.TiltedPositiveLaws

/-! Conditional positive moment at one step of the nested angular partition. -/

noncomputable section
open Set Finset MeasureTheory
namespace Favard

theorem laggedMixedTransfer_repeat (U h : ℝ) (v : ℕ) (F : ℝ → ℝ) :
    laggedMixedTransfer U (List.replicate v h) F = ((laggedTiltedTransfer h U)^[v]) F := by
  induction v with
  | zero => rfl
  | succ v ih => rw [List.replicate_succ,laggedMixedTransfer,ih,Function.iterate_succ_apply']

/-- The archived spatial certificate, on precisely the actual tilted operator. -/
def laggedSpatialPositiveMoment (h : ℝ) (r : ℕ) (C ρ : ℝ) : Prop :=
  ∀ U ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ v : ℕ,
    let F := ((laggedTiltedTransfer h U)^[v]) TiltedPositive.one
    Integrable (fun x => (F x)^r) ∧ (∫ x, (F x)^r) ≤ C*ρ^v

theorem laggedWidePositiveMoment {h U C ρ : ℝ} {r : ℕ} (hr : 0 < r)
    (hm : laggedSpatialPositiveMoment h r C ρ)
    (hU : U ∈ Icc (13821/18432:ℝ) (13827/18432)) (v : ℕ) :
    let F := laggedMixedTransfer U (List.replicate v h) laggedWide
    Integrable (fun x => (F x)^r) ∧ (∫ x, (F x)^r) ≤ (3:ℝ)^r*C*ρ^v := by
  obtain ⟨hI,hB⟩ := hm U hU v
  simpa only [TiltedPositive.op_eq_lagged, TiltedPositiveSpatialTools.wide,laggedWide,
    laggedMixedTransfer_repeat,mul_assoc] using
    TiltedPositiveSpatialTools.wide_moment_op (s := TiltedPositive.pairShift U)
      (TiltedPositive.laggedProb_nonneg h) hr v
      (by simpa only [TiltedPositive.op_eq_lagged] using hI)
      (by simpa only [TiltedPositive.op_eq_lagged] using hB)

theorem laggedChildMajorant_nonneg (P Q : List ℝ) (B : Set ℝ) (w : ℝ) (r : ℕ) (z : ℝ) :
    0 ≤ laggedChildMajorant P Q B w r z := by
  have hA : 0 ≤ laggedActiveMass B P := by
    rw [laggedActiveMass_eq_sum]
    exact Finset.sum_nonneg fun d _ => laggedActiveWeight_nonneg _ _ d
  exact mul_nonneg (pow_nonneg hA _) (Finset.sum_nonneg fun d _ =>
    mul_nonneg (laggedActiveWeight_nonneg _ _ d)
      (pow_nonneg (laggedMixedTransfer_nonneg _ _ laggedWide_nonneg _) _))

/-- A full parent partition costs only the one common frozen spatial moment. -/
theorem laggedChildMoment_sum {ι : Type*} [Fintype ι]
    (P : List ℝ) (B : Set ℝ) (child : ι → Set ℝ) {w h C ρ : ℝ} {r v : ℕ}
    (hr : 0 < r) (hv : v ≤ P.length)
    (hw : 3*w ∈ Icc (13821/18432:ℝ) (13827/18432))
    (hm : laggedSpatialPositiveMoment h r C ρ)
    (hBfin : volume B < ⊤) (hsub : ∀ i, child i ⊆ B) (hms : ∀ i, MeasurableSet (child i))
    (hdj : Pairwise fun i j => Disjoint (child i) (child j))
    (hwall : ∀ a ∈ B, 0 ≤ 3*a ∧ 3*a ≤ 3)
    (hchild : ∀ i a, a ∈ child i → ∀ b ∈ child i, |a-b| ≤ 1/((4:ℝ)^(P.length+v)*2048))
    (hparent : ∀ a ∈ B, |a-w| ≤ 1/((4:ℝ)^P.length*2048)) :
    (∑ i, volume.real (child i) * laggedActiveMass (child i) (P++List.replicate v h)^r) ≤
      laggedActiveMass B P^r*((10*(4:ℝ)^P.length)⁻¹*((3:ℝ)^r*C*ρ^v)) := by
  let Q := List.replicate v h
  let F := laggedChildMajorant P Q B w r
  obtain ⟨hI,hsp⟩ := laggedWidePositiveMoment hr hm hw v
  obtain ⟨hFI,hFB⟩ := laggedChildMajorant_integral P Q B w hr hI
  have hct (i : ι) : volume (child i) ≠ ⊤ := ((measure_mono (hsub i)).trans_lt hBfin).ne
  have hchildI (i : ι) : IntegrableOn F (child i) := hFI.mono_set (hsub i)
  have hA : 0 ≤ laggedActiveMass B P := by
    rw [laggedActiveMass_eq_sum]
    exact sum_nonneg fun d _ => laggedActiveWeight_nonneg _ _ d
  calc
    _ ≤ ∑ i, ∫ z in child i, F z := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_eq_mul,← setIntegral_const]
      apply setIntegral_mono_on (integrableOn_const (hct i)) (hchildI i) (hms i)
      intro z hz
      exact laggedChildMajorant_ge P Q hr (by simpa [Q] using hv) (hsub i) hwall hz
        (by simpa [Q] using hchild i) hparent
    _ = ∫ z in ⋃ i, child i, F z := (integral_iUnion_fintype hms hdj hchildI).symm
    _ ≤ ∫ z in B, F z := setIntegral_mono_set hFI
      (ae_of_all _ (laggedChildMajorant_nonneg P Q B w r))
      (ae_of_all _ (iUnion_subset hsub))
    _ ≤ _ := hFB.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsp (by positivity)) (pow_nonneg hA _))

end Favard
