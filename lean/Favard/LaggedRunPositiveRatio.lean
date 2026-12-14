import Favard.LaggedRunPositiveMesh
import Favard.LaggedRunLaw

/-! Ratio estimates on angular bins, with the prefix and suffix masses kept separate. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

abbrev laggedAngularCoordinate (t : ℝ) : ℝ := laggedU t/3

def laggedRatioBinValue (a c : ℝ) (P : List ℝ) (h : ℝ) (b : ℕ) (i : Fin (4^b)) : ℝ :=
  73*laggedLowerCap * laggedActiveMass (laggedMeshBin a c (P.length+b) i) (P++List.replicate b h) /
    laggedActiveMass (laggedMeshBin a c P.length 0) P

theorem laggedRatioBinValue_nonneg (a c : ℝ) (P : List ℝ) (h : ℝ) (b : ℕ) (i : Fin (4^b)) :
    0 ≤ laggedRatioBinValue a c P h b i :=
  div_nonneg (mul_nonneg (by positivity) (laggedActiveMass_nonneg _ _)) (laggedActiveMass_nonneg _ _)

theorem laggedRunR_le_binValue {a c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2048)
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (h : ℝ) (b : ℕ) (i : Fin (4^b))
    (hstrip : laggedMeshBin a c P.length 0 ⊆ laggedAngularWalls)
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hz : laggedAngularCoordinate t ∈ laggedMeshBin a c (P.length+b) i) :
    laggedRunR P h b t ≤ laggedRatioBinValue a c P h b i := by
  let z := laggedAngularCoordinate t
  let B := laggedMeshBin a c P.length 0
  have hsub := laggedMeshBin_child_subset (a := a) hc P.length b 0 i
  have hzB : z ∈ B := hsub (by simpa only [zero_mul,zero_add] using hz)
  have he : 3*z = laggedU t := by dsimp [z]; ring
  have hA : 0 < laggedActiveMass B P := (laggedRunD_pos P ht).trans_le (by
    simpa only [he,laggedRunD] using laggedTent_le_active B P hzB)
  have hB := (laggedActive_flatLower_le (hstrip hzB) (fun x hx => hstrip hx) P hP
    (fun x hx => laggedMeshBin_diameter_small hc hc' P.length 0 x hx z hzB)).trans
      (mul_le_mul_of_nonneg_left ((laggedFlatLowerCertificate (hstrip hzB)).test_le_tent P) (by norm_num))
  simp only [he] at hB
  have hC := laggedTent_le_active (laggedMeshBin a c (P.length+b) i) (P++List.replicate b h) (w := z) hz
  rw [he] at hC
  change laggedRunD (P++List.replicate b h) t / laggedRunD P t ≤
    (73*laggedLowerCap)*laggedActiveMass (laggedMeshBin a c (P.length+b) i) (P++List.replicate b h) /
      laggedActiveMass B P
  apply (le_div_iff₀ hA).mpr
  calc
    _ ≤ (laggedRunD (P++List.replicate b h) t / laggedRunD P t)*((73*laggedLowerCap)*laggedRunD P t) :=
      mul_le_mul_of_nonneg_left (by simpa only [laggedRunD,mul_assoc] using hB)
        (div_nonneg (laggedRunD_nonneg _ _) (laggedRunD_nonneg _ _))
    _ = (73*laggedLowerCap)*laggedRunD (P++List.replicate b h) t := by
      field_simp [(laggedRunD_pos P ht).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)

theorem laggedRatioBinMoment_bound {h C ρ c : ℝ} {r : ℕ} (hr : 0 < r)
    (hm : laggedSpatialPositiveMoment h r C ρ) (hρ : 0 ≤ ρ) (hc : 0 < c) (hc' : c ≤ 1/2048) :
    ∃ D ≥ (0:ℝ), ∃ d : ℕ, ∀ (a : ℝ) (P : List ℝ), 1 ≤ P.length →
      laggedMeshBin a c P.length 0 ⊆ laggedAngularWalls → ∀ b : ℕ,
        (∑ i : Fin (4^b), volume.real (laggedMeshBin a c (P.length+b) i) *
          (laggedRatioBinValue a c P h b i)^r) ≤
          D*((b:ℝ)+1)^d*ρ^b*volume.real (laggedMeshBin a c P.length 0) := by
  obtain ⟨A,hA,d,hgrid⟩ := laggedGridMoment_bound hr hm hρ hc hc'
  let K := 73*laggedLowerCap
  refine ⟨K^r*A,mul_nonneg (by positivity) (zero_le_one.trans hA),d,?_⟩
  intro a P hm hstrip b
  let B := laggedMeshBin a c P.length 0
  let M := laggedActiveMass B P
  have hM : 0 ≤ M := laggedActiveMass_nonneg _ _
  have he : (∑ i : Fin (4^b), volume.real (laggedMeshBin a c (P.length+b) i) *
          (laggedRatioBinValue a c P h b i)^r) = (K/M)^r*laggedGridMoment a c P h b r := by
    rw [laggedGridMoment,mul_sum]
    apply sum_congr rfl
    intro i _
    let N := laggedActiveMass (laggedMeshBin a c (P.length+b) i) (P++List.replicate b h)
    change _ * (K*N/M)^r = (K/M)^r * (_ * N^r)
    rw [show K*N/M = (K/M)*N by ring,mul_pow]
    ring
  rw [he]
  by_cases hM₀ : M = 0
  · simp only [hM₀,div_zero,zero_pow hr.ne',zero_mul]
    positivity
  · have hg := hgrid a P hm hstrip b
    change laggedGridMoment a c P h b r ≤ A*((b:ℝ)+1)^d*ρ^b*(volume.real B*M^r) at hg
    calc
      _ ≤ (K/M)^r*(A*((b:ℝ)+1)^d*ρ^b*(volume.real B*M^r)) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg (div_nonneg (by positivity) hM) _)
      _ = _ := by
        rw [div_pow]
        field_simp [pow_ne_zero r hM₀]
        ring

end Favard
