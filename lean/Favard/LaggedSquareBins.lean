import Favard.LaggedSquareBin
import Favard.RelativeSpatialSobolev
import Favard.RelativeSpatialPartition

/-! The fixed-spatial Sobolev step and summation over actual angular bins.
The derivative is taken with spatial input held fixed. -/
noncomputable section
open Finset Set MeasureTheory
open scoped NNReal
namespace Favard

def laggedSpaceEnergy (e : Bool) (h : ℝ) (b : ℕ) (u z : ℝ) : ℝ :=
  if e then (deriv (fun w => laggedSuffixIncrement h b w u) z)^2
  else (laggedSuffixIncrement h b z u)^2

theorem laggedSpaceEnergy_nonneg (e : Bool) (h : ℝ) (b : ℕ) (u z : ℝ) :
    0 ≤ laggedSpaceEnergy e h b u z := by
  cases e <;> exact sq_nonneg _

set_option maxHeartbeats 900000 in
theorem lagged_square_one_bin (P : List ℝ) (h : ℝ) (b : ℕ)
    {c d : ℝ} (hcd : c < d) (hI : Set.Icc c d ⊆ Set.Icc (0:ℝ) 1)
    {D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ z ∈ Set.Icc c d, 0 < D z)
    (hcount : ∀ z ∈ Set.Icc c d, laggedActiveMass (Set.Icc c d) P ≤ C*D z)
    (hlip : ∀ u : ℝ, ∃ K : ℝ≥0, LipschitzWith K (fun z => laggedSuffixIncrement h b z u))
    (hspace : ∀ e, Integrable (Function.uncurry (laggedSpaceEnergy e h b))
      (volume.prod (volume.restrict (Set.Icc c d)))) :
    (∫ z in Set.Icc c d, (laggedMixedIncrement P h b z/D z)^2) ≤
      (C^2*(kernelScale P.length/10)) *
        ((2/(d-c))*(∫ z in Set.Icc c d, ∫ u, laggedSpaceEnergy false h b u z) +
          (2*(d-c))*(∫ z in Set.Icc c d, ∫ u, laggedSpaceEnergy true h b u z)) := by
  let L := d-c
  let E (e : Bool) (u : ℝ) := ∫ z in Set.Icc c d, laggedSpaceEnergy e h b u z
  let M (u : ℝ) := (2/L)*E false u+(2*L)*E true u
  have hL : 0 < L := sub_pos.mpr hcd
  have hEi (e : Bool) : Integrable (E e) := (hspace e).integral_prod_left
  have hE (e : Bool) (u : ℝ) : 0 ≤ E e u := integral_nonneg (laggedSpaceEnergy_nonneg e h b u)
  have hM : Integrable M := ((hEi false).const_mul (2/L)).add ((hEi true).const_mul (2*L))
  have hM₀ (u) : 0 ≤ M u :=
    add_nonneg (mul_nonneg (by positivity) (hE _ _)) (mul_nonneg (by positivity) (hE _ _))
  have hbound (z) (hz : z ∈ Set.Icc c d) (u) : (laggedSuffixIncrement h b z u)^2 ≤ M u := by
    obtain ⟨K,hK⟩ := hlip u
    have hb := relative_bin_sobolev hK hcd hz
    change L*(laggedSuffixIncrement h b z u)^2 ≤ 2*E false u+2*L^2*E true u at hb
    calc
      _ ≤ (2*E false u+2*L^2*E true u)/L := (le_div_iff₀ hL).2 (by linarith only [hb])
      _ = _ := by dsimp only [M]; field_simp <;> ring
  have hbin := lagged_bin_weighted_affine P h b hI measurableSet_Icc hC hD hcount hM hM₀ hbound
  have hswap (e : Bool) : (∫ u, E e u) = ∫ z in Set.Icc c d, ∫ u, laggedSpaceEnergy e h b u z :=
    integral_integral_swap (hspace e)
  dsimp only [M] at hbin
  rw [integral_add ((hEi false).const_mul _) ((hEi true).const_mul _),
    integral_const_mul,integral_const_mul,hswap false,hswap true] at hbin
  exact hbin

set_option maxHeartbeats 900000 in
theorem lagged_square_over_bins (P : List ℝ) (h : ℝ) (b : ℕ) {c d : ℝ}
    (hcd : c < d) (hI : Set.Icc c d ⊆ Set.Icc (0:ℝ) 1)
    {D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ∈ Set.Icc c d, 0 < D z)
    (hcount : ∀ {a b' : ℝ}, Set.Icc a b' ⊆ Set.Icc c d → b'-a ≤ kernelScale P.length/2048 →
      ∀ z ∈ Set.Icc a b', laggedActiveMass (Set.Icc a b') P ≤ C*D z)
    (hlip : ∀ u : ℝ, ∃ K : ℝ≥0, LipschitzWith K (fun z => laggedSuffixIncrement h b z u))
    (hspace : ∀ e, Integrable (Function.uncurry (laggedSpaceEnergy e h b))
      (volume.prod (volume.restrict (Set.Icc c d))))
    (hG : IntegrableOn (fun z => (laggedMixedIncrement P h b z/D z)^2) (Set.Icc c d)) :
    (∫ z in Set.Icc c d, (laggedMixedIncrement P h b z/D z)^2) ≤
      (C^2*(2048+1/(d-c))/5) *
        ((∫ z in Set.Icc c d, ∫ u, laggedSpaceEnergy false h b u z) +
          (kernelScale P.length)^2*(∫ z in Set.Icc c d, ∫ u, laggedSpaceEnergy true h b u z)) := by
  let δ := kernelScale P.length
  let K := C^2*(2048+1/(d-c))/5
  let E (e : Bool) (z : ℝ) := ∫ u, laggedSpaceEnergy e h b u z
  let G (z : ℝ) := (laggedMixedIncrement P h b z/D z)^2
  have hδ : 0 < δ := kernelScale_pos _
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ)≤1/4) (by norm_num)
  have hl : 0 < d-c := sub_pos.mpr hcd
  have hiE (e : Bool) : IntegrableOn (E e) (Set.Icc c d) := (hspace e).integral_prod_right
  have hE (e : Bool) (z : ℝ) : 0 ≤ E e z := integral_nonneg (laggedSpaceEnergy_nonneg e h b · z)
  obtain ⟨n,L,x,hL,hLδ,hδL,h₀,hn,hmono,hstep⟩ := relative_equal_bins hcd hδ hδ₁
    (by norm_num : (0:ℝ)<2048)
  have hLle : L ≤ δ := by
    have hle : δ/(2048:ℝ) ≤ δ := div_le_self hδ.le (by norm_num)
    exact hLδ.trans hle
  have hcoef₀ : C^2*(δ/10)*(2/L) ≤ K := by
    have hh := mul_le_mul_of_nonneg_left hδL (show 0 ≤ C^2/5 by positivity)
    dsimp only [K]
    calc
      _ = (C^2/5)*(δ/L) := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  have hcoef₁ : C^2*(δ/10)*(2*L) ≤ K*δ^2 := by
    have hB : 1 ≤ 2048+1/(d-c) := by linarith only [(one_div_pos.mpr hl).le]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLle hδ.le)
      (show 0 ≤ C^2/5 by positivity)
    have hhh := mul_le_mul_of_nonneg_right hB (show 0 ≤ C^2/5*δ^2 by positivity)
    dsimp only [K]
    nlinarith only [hh,hhh]
  have hbin (j : ℕ) (hj : j ∈ range n) :
      (∫ z in Set.Icc (x j) (x (j+1)), G z) ≤
        K*((∫ z in Set.Icc (x j) (x (j+1)), E false z)+δ^2*(∫ z in Set.Icc (x j) (x (j+1)), E true z)) := by
    have hleft : c ≤ x j := h₀ ▸ hmono.monotone (Nat.zero_le j)
    have hright : x (j+1) ≤ d := hn ▸ hmono.monotone (Nat.succ_le_of_lt (mem_range.mp hj))
    have hsub : Set.Icc (x j) (x (j+1)) ⊆ Set.Icc c d := Icc_subset_Icc hleft hright
    have hbinSpace (e : Bool) : Integrable (Function.uncurry (laggedSpaceEnergy e h b))
        (volume.prod (volume.restrict (Set.Icc (x j) (x (j+1))))) :=
      (hspace e).mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
    have hh := lagged_square_one_bin P h b (hmono (Nat.lt_succ_self j)) (hsub.trans hI) hC
      (fun z hz => hD z (hsub hz)) (hcount hsub ((hstep j) ▸ hLδ)) hlip hbinSpace
    rw [hstep j] at hh
    let V (e : Bool) := ∫ z in Set.Icc (x j) (x (j+1)), E e z
    have hV (e : Bool) : 0 ≤ V e := integral_nonneg (hE e)
    refine hh.trans ?_
    change C^2*(δ/10)*(2/L*V false+2*L*V true) ≤ K*(V false+δ^2*V true)
    have h0 := mul_le_mul_of_nonneg_right hcoef₀ (hV false)
    have h1 := mul_le_mul_of_nonneg_right hcoef₁ (hV true)
    linarith only [h0,h1]
  have hsum := Finset.sum_le_sum hbin
  rw [← mul_sum,sum_add_distrib,← mul_sum,
    relative_sum_bins h₀ hn hmono.monotone hG,
    relative_sum_bins h₀ hn hmono.monotone (hiE false),
    relative_sum_bins h₀ hn hmono.monotone (hiE true)] at hsum
  exact hsum

end Favard
#print axioms Favard.lagged_square_one_bin
#print axioms Favard.lagged_square_over_bins
