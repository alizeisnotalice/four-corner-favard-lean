import Favard.RelativeSpatialEnergy
import Favard.RelativeSpatialPartition

/-! The relative-moment spatial reduction over the whole normalized slope interval. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- Constant in the spatial estimate on a compact normalized slope interval. -/
def relativeSpatialConstant (c d ε : ℝ) : ℝ :=
  ((4*(384+1/ε))^2/32)*(32+1/(d-c))

theorem relative_spatial_bound (m b : ℕ) {c d ε : ℝ} (hcd : c < d)
    (hc : 1/3 ≤ c) (hd : d ≤ 1/2) (hε : 0 < ε)
    (hx : ∀ z ∈ Set.Icc c d, |3-6*z| ≤ 1-ε) :
    (∫ z in Set.Icc c d, ((triangleKernel (m+b+1) z - triangleKernel (m+b) z)/triangleKernel m z)^2) ≤
      relativeSpatialConstant c d ε *
        ((∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy false b u z) +
          (kernelScale m)^2*(∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy true b u z)) := by
  let δ := kernelScale m
  let B := 32+1/(d-c)
  let C := (4*(384+1/ε))^2/32
  let K := relativeSpatialConstant c d ε
  let G (z : ℝ) := ((triangleKernel (m+b+1) z - triangleKernel (m+b) z)/triangleKernel m z)^2
  let E (e : Bool) (z : ℝ) := ∫ u, relativeSpaceEnergy e b u z
  have hδ : 0 < δ := kernelScale_pos _
  have hδ₁ : δ ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith [one_div_pos.mpr (sub_pos.mpr hcd)]
  have hK : K=C*B := rfl
  have hD (z) (hz : z ∈ Set.Icc c d) : 0 < triangleKernel m z := by
    rw [triangleKernel_eq_relativeProfile]
    exact div_pos (relativeProfile_pos m ⟨hc.trans hz.1,hz.2.trans hd⟩ hε (hx _ hz)) (by norm_num)
  have hiG : IntegrableOn G (Set.Icc c d) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (((continuous_triangleKernel _).continuousOn.sub (continuous_triangleKernel _).continuousOn).div
      (continuous_triangleKernel _).continuousOn (fun z hz => (hD z hz).ne')).pow 2
  have hiE (e : Bool) : IntegrableOn (E e) (Set.Icc c d) :=
    (integrable_relativeSpaceEnergy e b (show 0<c by linarith) (show d<1 by linarith)).integral_prod_right
  have hE (e : Bool) (z) : 0 ≤ E e z := integral_nonneg fun u => relativeSpaceEnergy_nonneg _ _ _ _
  obtain ⟨n,L,x,hL,hLδ,hδL,h₀,hn,hmono,hstep⟩ := relative_equal_bins hcd hδ hδ₁ (by norm_num : (0:ℝ)<32)
  have hLle : L ≤ δ := by linarith
  have hcoef₀ : C*(δ/L) ≤ K := hK ▸ mul_le_mul_of_nonneg_left hδL hC
  have hcoef₁ : C*(δ*L) ≤ K*δ^2 := by
    rw [hK]
    calc
      _ ≤ C*(δ*δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLle hδ.le) hC
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg hC (sq_nonneg δ))]
  have hbin (j : ℕ) (hj : j ∈ range n) :
      (∫ z in Set.Icc (x j) (x (j+1)), G z) ≤ K*((∫ z in Set.Icc (x j) (x (j+1)), E false z) +
        δ^2*(∫ z in Set.Icc (x j) (x (j+1)), E true z)) := by
    have hleft : c ≤ x j := h₀ ▸ hmono.monotone (Nat.zero_le j)
    have hright : x (j+1) ≤ d := hn ▸ hmono.monotone (Nat.succ_le_of_lt (mem_range.mp hj))
    have hh := relative_spatial_bin_bound m b (hmono (Nat.lt_succ_self _)) (hc.trans hleft)
      (hright.trans hd) hε (fun z hz => hx z (Set.Icc_subset_Icc hleft hright hz)) ((hstep j) ▸ hLδ)
    let V (e : Bool) := ∫ z in Set.Icc (x j) (x (j+1)), E e z
    have hV (e) : 0 ≤ V e := integral_nonneg (hE e)
    rw [hstep j] at hh
    refine hh.trans ?_
    change (4*(384+1/ε))^2/16*(δ/4)*(2/L*V false+2*L*V true) ≤ K*(V false+δ^2*V true)
    calc
      _ = (C*(δ/L))*V false+(C*(δ*L))*V true := by dsimp only [C]; ring
      _ ≤ _ := by
        have h := add_le_add (mul_le_mul_of_nonneg_right hcoef₀ (hV false))
          (mul_le_mul_of_nonneg_right hcoef₁ (hV true))
        linarith only [h]
  have hsum := sum_le_sum hbin
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hsum
  rw [relative_sum_bins h₀ hn hmono.monotone hiG,relative_sum_bins h₀ hn hmono.monotone (hiE false),
    relative_sum_bins h₀ hn hmono.monotone (hiE true)] at hsum
  exact hsum

/-- Whole interval form for every compact positive-length subinterval of (1/3,1/2]. -/
theorem relative_spatial_bound_interior (m b : ℕ) {c d : ℝ} (hc : 1/3 < c) (hcd : c < d)
    (hd : d ≤ 1/2) :
    (∫ z in Set.Icc c d, ((triangleKernel (m+b+1) z - triangleKernel (m+b) z)/triangleKernel m z)^2) ≤
      relativeSpatialConstant c d (6*c-2) *
        ((∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy false b u z) +
          (kernelScale m)^2*(∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy true b u z)) := by
  apply relative_spatial_bound m b hcd hc.le hd (by linarith)
  intro z hz
  rw [abs_of_nonneg (by linarith [hz.2] : 0 ≤ 3-6*z)]
  linarith [hz.1]

end Favard
