import Favard.LaggedRunPositiveBlock
import Favard.LaggedRunDoubling
import Favard.LaggedRunMeshBasic

/-! Positive moments for any number of delayed suffix digits, using the nested angular mesh. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def laggedAngularWalls : Set ℝ := {z | 3*z ∈ Icc (13821/18432:ℝ) (13827/18432)}

theorem laggedMeshBin_diameter_small {a c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2048) (m i : ℕ) :
    ∀ x ∈ laggedMeshBin a c m i, ∀ y ∈ laggedMeshBin a c m i,
      |x-y| ≤ 1/((4:ℝ)^m*2048) := by
  intro x hx y hy
  refine (laggedMeshBin_diameter hc m i x hx y hy).trans ?_
  unfold laggedMeshWidth
  rw [mul_comm, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hc' (by positivity)

def laggedGridMoment (a c : ℝ) (P : List ℝ) (h : ℝ) (b r : ℕ) : ℝ :=
  ∑ i : Fin (4^b), volume.real (laggedMeshBin a c (P.length+b) i) *
    (laggedActiveMass (laggedMeshBin a c (P.length+b) i) (P++List.replicate b h))^r

theorem laggedGridMoment_zero (a c : ℝ) (P : List ℝ) (h : ℝ) (r : ℕ) :
    laggedGridMoment a c P h 0 r = volume.real (laggedMeshBin a c P.length 0) *
      (laggedActiveMass (laggedMeshBin a c P.length 0) P)^r := by
  simp [laggedGridMoment]

theorem laggedActiveMass_nonneg (P : List ℝ) (B : Set ℝ) : 0 ≤ laggedActiveMass B P := by
  rw [laggedActiveMass_eq_sum]
  exact sum_nonneg fun d _ => laggedActiveWeight_nonneg _ _ d

theorem laggedGridMoment_nonneg (a c : ℝ) (P : List ℝ) (h : ℝ) (b r : ℕ) :
    0 ≤ laggedGridMoment a c P h b r :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (laggedActiveMass_nonneg _ _) _)

theorem laggedGridMoment_step (a c : ℝ) (P : List ℝ) (h : ℝ) (b v : ℕ)
    (hv : v ≤ P.length+b) {r : ℕ} (hr : 0 < r) {C ρ : ℝ} (hm : laggedSpatialPositiveMoment h r C ρ)
    (hc : 0 < c) (hc' : c ≤ 1/2048) (hstrip : laggedMeshBin a c P.length 0 ⊆ laggedAngularWalls) :
    laggedGridMoment a c P h (b+v) r ≤ (((3:ℝ)^r*C)/(10*c)) * ρ^v * laggedGridMoment a c P h b r := by
  let m := P.length+b
  let Q := P++List.replicate b h
  have hQ : Q.length = m := by simp [Q, m]
  let e : Fin (4^b) × Fin (4^v) ≃ Fin (4^(b+v)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_add 4 b v).symm).toEquiv
  have he (z : Fin (4^b) × Fin (4^v)) : (e z).val = z.1.val*4^v+z.2.val := by
    dsimp [e, finProdFinEquiv, Fin.castOrderIso]
    ac_rfl
  unfold laggedGridMoment
  rw [← (e.sum_comp fun i => volume.real (laggedMeshBin a c (P.length+(b+v)) i) *
    (laggedActiveMass (laggedMeshBin a c (P.length+(b+v)) i) (P++List.replicate (b+v) h))^r),
    Fintype.sum_prod_type]
  simp_rw [he, ← Nat.add_assoc, List.replicate_add, ← List.append_assoc]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let B := laggedMeshBin a c m i
  let w := a+((i:ℝ)+1)*laggedMeshWidth c m
  have hw : w ∈ B := ⟨by dsimp [w,B,laggedMeshBin]; nlinarith only [laggedMeshWidth_pos hc m], le_rfl⟩
  have hB : B ⊆ laggedAngularWalls := by
    have hsub := laggedMeshBin_child_subset (a := a) hc P.length b 0 i
    simpa only [zero_mul, zero_add, B, m] using hsub.trans hstrip
  let kids (j : Fin (4^v)) := laggedMeshBin a c (m+v) ((i:ℕ)*4^v+j)
  have hfin : volume B < ⊤ := by
    dsimp [B,laggedMeshBin]
    exact isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self)
  have hwall (z : ℝ) (hz : z ∈ B) : 0 ≤ 3*z ∧ 3*z ≤ 3 := by
    have hz' : 3*z ∈ Icc (13821/18432:ℝ) (13827/18432) := hB hz
    exact ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩
  have hblock := laggedChildMoment_sum Q B kids hr (by simpa only [hQ] using hv) (hB hw) hm hfin
    (laggedMeshBin_child_subset hc m v i) (fun _ => measurableSet_Ioc)
    (by
      intro j j' hne
      dsimp [kids]
      apply laggedMeshBin_disjoint hc (m+v)
      intro hj
      exact hne (Fin.ext (by omega)))
    hwall
    (fun j => by simpa only [hQ] using laggedMeshBin_diameter_small (a := a) hc hc' (m+v) ((i:ℕ)*4^v+j))
    (fun z hz => by simpa only [hQ] using laggedMeshBin_diameter_small hc hc' m i z hz w hw)
  simp only [hQ] at hblock
  refine hblock.trans_eq ?_
  rw [laggedMeshBin_volume hc]
  unfold laggedMeshWidth
  field_simp
  ring

theorem laggedGridMoment_bound {h C ρ c : ℝ} {r : ℕ} (hr : 0 < r)
    (hm : laggedSpatialPositiveMoment h r C ρ) (hρ : 0 ≤ ρ) (hc : 0 < c) (hc' : c ≤ 1/2048) :
    ∃ D ≥ (1:ℝ), ∃ d : ℕ, ∀ (a : ℝ) (P : List ℝ), 1 ≤ P.length →
      laggedMeshBin a c P.length 0 ⊆ laggedAngularWalls → ∀ b : ℕ,
        laggedGridMoment a c P h b r ≤ D*((b:ℝ)+1)^d*ρ^b *
          (volume.real (laggedMeshBin a c P.length 0) * (laggedActiveMass (laggedMeshBin a c P.length 0) P)^r) := by
  let D := max 1 (((3:ℝ)^r*C)/(10*c))
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨d, hd⟩ := laggedDoubling_polynomial hD hρ
  refine ⟨D,hD,d,?_⟩
  intro a P hP hstrip b
  let E (k : ℕ) := laggedGridMoment a c P h (k-P.length) r
  have hE (k v : ℕ) (hk : P.length ≤ k) (hv : v ≤ k) : E (k+v) ≤ D*ρ^v*E k := by
    have hstep := laggedGridMoment_step a c P h (k-P.length) v
      (by rwa [Nat.add_sub_of_le hk]) hr hm hc hc' hstrip
    change laggedGridMoment a c P h (k+v-P.length) r ≤ D*ρ^v*laggedGridMoment a c P h (k-P.length) r
    rw [show k+v-P.length=k-P.length+v by omega]
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ _)) (laggedGridMoment_nonneg _ _ _ _ _ _))
  have he := hd P.length hP E (fun k => laggedGridMoment_nonneg a c P h _ r) hE b
  simpa only [E,Nat.add_sub_cancel_left,Nat.sub_self,laggedGridMoment_zero] using he

end Favard
