import Favard.ExteriorBlocks
import Mathlib.Algebra.Order.Chebyshev

/-! The bin moments in the disjoint-block estimate count labeled endpoints. -/
noncomputable section
open Set MeasureTheory Filter Classical
namespace Favard

def binCount (m : ℕ) (t : ℝ) (k : ℕ) : ℝ := (endpointWords m t k).card

def binMoment (m : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  gridWidth m * ∑ k ∈ occupiedBins m t, binCount m t k ^ r

private theorem bin_total (m : ℕ) (t : ℝ) :
    ∑ k ∈ occupiedBins m t, binCount m t k = (4:ℝ)^m := by
  have h : (∑ k ∈ occupiedBins m t, (endpointWords m t k).card) = 4^m := by
    simp only [endpointWords]
    rw [ Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr]
    · exact Finset.card_range _
    · exact fun i hi => Finset.mem_image_of_mem _ hi
  unfold binCount
  exact_mod_cast h

private theorem good_total (m : ℕ) (t T : ℝ) :
    ∑ k ∈ heavyBins m t T, binCount m t k = ((successWords m t T).card : ℝ) := by
  have h : (∑ k ∈ heavyBins m t T, (endpointWords m t k).card) = (successWords m t T).card :=
    Finset.sum_card_fiberwise_eq_card_filter ..
  unfold binCount
  exact_mod_cast h

/-- Cauchy--Schwarz for the size-biased bin seen by a uniformly sampled word. -/
theorem blockSuccess_moments (m : ℕ) (t : ℝ) {T : ℝ} (hT : 0 < T)
    (hmean : 2*T ≤ binMoment m t 2) :
    T^2 ≤ blockSuccess m t T * binMoment m t 3 := by
  classical
  let b := binCount m t
  let A := occupiedBins m t
  let H := heavyBins m t T
  let u := gridWidth m
  have hu : 0 < u := gridWidth_pos _
  have hb (k : ℕ) : 0 ≤ b k := Nat.cast_nonneg _
  have hsub : H ⊆ A := Finset.filter_subset _ _
  have hsmall : ∑ k ∈ A \ H, (b k)^2 ≤ (4:ℝ)^m*T := by
    calc
      _ ≤ ∑ k ∈ A \ H, b k * T := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt : b k < T := lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hk).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1,h⟩))
        rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le (hb k)
      _ = (∑ k ∈ A \ H, b k) * T := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun k _ _ => hb k)).trans_eq
          (bin_total m t)) hT.le
  have hsum := Finset.sum_sdiff hsub (f := fun k => (b k)^2)
  have hn : u * (4:ℝ)^m = 1 := by dsimp [u,gridWidth]; field_simp
  have hhigh : T ≤ u * ∑ k ∈ H, (b k)^2 := by
    change 2*T ≤ u * ∑ k ∈ A, (b k)^2 at hmean
    rw [← hsum,mul_add] at hmean
    have hh := mul_le_mul_of_nonneg_left hsmall hu.le
    rw [←mul_assoc,hn,one_mul] at hh
    linarith only [hh,hmean]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul H (r:=fun k => (b k)^2)
    (f:=b) (g:=fun k => (b k)^3) (fun k _ => hb k) (fun k _ => pow_nonneg (hb k) _) (fun k _ => by ring_nf; rfl)
  have hcub : ∑ k ∈ H, (b k)^3 ≤ ∑ k ∈ A, (b k)^3 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg (hb k) _)
  have hw : u*(∑ k ∈ H, b k) = blockSuccess m t T := by
    rw [good_total]; dsimp [u,gridWidth,blockSuccess]; ring
  calc
    T^2 ≤ (u * ∑ k ∈ H, (b k)^2)^2 := pow_le_pow_left₀ hT.le hhigh _
    _ = u^2 * (∑ k ∈ H, (b k)^2)^2 := mul_pow ..
    _ ≤ u^2 * ((∑ k ∈ H, b k) * ∑ k ∈ A, (b k)^3) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hcub (Finset.sum_nonneg fun k _ => hb k))) (sq_nonneg _)
    _ = (u*(∑ k ∈ H, b k)) * (u*(∑ k ∈ A, (b k)^3)) := by ring
    _ = _ := by rw [hw]; rfl

private def wordInd (m i : ℕ) (t : ℝ) := (wordHull m i t).indicator (fun _ => (1:ℝ))

private def binMult (m : ℕ) (t : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ endpointWords m t k, wordInd m i t x

private theorem ind_nonneg (m i : ℕ) (t x : ℝ) : 0 ≤ wordInd m i t x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

private theorem ind_integrable (m i : ℕ) (t : ℝ) : Integrable (wordInd m i t) := by
  rw [wordInd,wordHull,integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem ind_mass (m i : ℕ) (t : ℝ) : (∫ x, wordInd m i t x) = gridWidth m := by
  rw [wordInd, wordHull, integral_indicator_const _ measurableSet_Icc, smul_eq_mul,mul_one,
    Real.volume_real_Icc_of_le (by linarith only [show 0 ≤ ((4:ℝ)^m)⁻¹ by positivity])]
  dsimp [gridWidth]; ring

private theorem bin_nonneg (m : ℕ) (t : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ binMult m t k x :=
  Finset.sum_nonneg fun i _ => ind_nonneg m i t x

private theorem bin_le (m : ℕ) (t : ℝ) (k : ℕ) (x : ℝ) : binMult m t k x ≤ binCount m t k := by
  calc
    _ ≤ ∑ _i ∈ endpointWords m t k, (1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [wordInd,Set.indicator]; split <;> norm_num
    _ = _ := by simp [binCount]

private theorem bin_integrable (m : ℕ) (t : ℝ) (k : ℕ) : Integrable (binMult m t k) :=
  integrable_finsetSum _ fun i _ => ind_integrable m i t

private theorem bin_mass (m : ℕ) (t : ℝ) (k : ℕ) :
    (∫ x, binMult m t k x) = binCount m t k * gridWidth m := by
  rw [show binMult m t k = fun x => ∑ i ∈ endpointWords m t k, wordInd m i t x from rfl,
    integral_finsetSum _ (fun i _ => ind_integrable m i t)]
  simp only [ind_mass,Finset.sum_const,nsmul_eq_mul,binCount]

private theorem Z_eq_bins (m : ℕ) (t x : ℝ) :
    Z m t x = ∑ k ∈ occupiedBins m t, binMult m t k x := by
  rw [show (∑ k ∈ occupiedBins m t, binMult m t k x) = ∑ i ∈ Finset.range (4^m), wordInd m i t x
      from Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _]
  have hh := Z_prefix_expansion m 0 t x
  rw [zero_add,copySum] at hh
  refine hh.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hp : 0 < (4:ℝ)^m := by positivity
  have hm : (4:ℝ)^m * (x-prefixStart m i t) ∈ Icc (0:ℝ) 1 ↔ x ∈ wordHull m i t := by
    simp only [wordHull,mem_Icc,mul_nonneg_iff_of_pos_left hp,sub_nonneg,← le_div_iff₀' hp,one_div]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  by_cases hx : x ∈ wordHull m i t
  · simp [Z,wordInd,hx,hm.mpr hx]
  · simp [Z,wordInd,hx,mt hm.mp hx]

private theorem bin_supported (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {x : ℝ}
    (hx : x ∉ doubleBin m k) : binMult m t k x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply indicator_of_notMem
  intro hh
  exact hx ((Finset.mem_filter.mp hi).2 ▸ wordHull_subset_doubleBin m i ht hh)

private theorem hit_bins_card (m : ℕ) (A : Finset ℕ) (x : ℝ) :
    (A.filter fun k => x ∈ doubleBin m k).card ≤ 3 := by
  let N := gridIndex m x
  have hsub : (A.filter fun k => x ∈ doubleBin m k) ⊆ Finset.Icc (N-2) N := by
    intro k hk
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hk).2
    have hw := gridWidth_pos m
    have hx : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg k) hw.le).trans hl
    obtain ⟨h₁,h₂⟩ := gridIndex_bounds m hx
    have hlo : k ≤ N := by
      by_contra! h
      have hh : (N:ℝ)+1 ≤ k := by exact_mod_cast (show N+1 ≤ k by omega)
      exact (not_lt_of_ge (show ((N:ℝ)+1)*gridWidth m ≤ x from
        (mul_le_mul_of_nonneg_right hh hw.le).trans hl)) h₂
    have hhi : N ≤ k+2 := by
      have hh : (N:ℝ) ≤ (k:ℝ)+2 := (mul_le_mul_iff_left₀ hw).mp (h₁.trans hr)
      exact_mod_cast hh
    exact Finset.mem_Icc.mpr ⟨by omega,hlo⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]; omega

/-- The size-biased endpoint-bin mean is at least one third of the
true spatial energy. The closed doubled bins have overlap at most three. -/
theorem energy_le_binMoment (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    energy m t ≤ 3 * binMoment m t 2 := by
  classical
  let A := occupiedBins m t
  let b := binCount m t
  let g := binMult m t
  have bound (x : ℝ) : (Z m t x)^2 ≤ 3*(∑ k ∈ A, b k*g k x) := by
    let S := A.filter fun k => x ∈ doubleBin m k
    have hS : S ⊆ A := Finset.filter_subset _ _
    have he : ∑ k ∈ S, g k x = Z m t x := by
      rw [Z_eq_bins]
      exact Finset.sum_subset hS (fun k hk h => bin_supported m ht k
        (fun hx => h (Finset.mem_filter.mpr ⟨hk,hx⟩)))
    rw [← he]
    refine (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun k => g k x)).trans ?_
    have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hit_bins_card m A x
    refine mul_le_mul hc ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    calc
      _ ≤ ∑ k ∈ S, b k * g k x := Finset.sum_le_sum fun k _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (bin_le m t k x) (bin_nonneg m t k x)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (bin_nonneg m t k x)
  have hi : ∀ k ∈ A, Integrable (fun x => b k*g k x) := fun k _ => (bin_integrable m t k).const_mul _
  calc
    _ ≤ ∫ x, 3*(∑ k ∈ A, b k*g k x) := integral_mono (integrable_Z_sq m t)
      ((integrable_finsetSum _ hi).const_mul _) bound
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ hi,binMoment,Finset.mul_sum (occupiedBins m t) _ (gridWidth m)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul,bin_mass]
      dsimp only [b]; ring

private theorem Z_cube_int (m : ℕ) (t : ℝ) : Integrable fun x => Z m t x ^ 3 := by
  simp_rw [pow_succ _ 2]
  exact (integrable_Z_sq m t).mul_bdd (integrable_Z m t).aestronglyMeasurable
    (c := 4^m) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Z_nonneg m t x)]; exact Z_le_pow ..)

/-- Jensen's bound on each doubled bin, summed using the disjoint labels.
The tangent to x cubed at half the mean count suffices. -/
theorem cubic_binMoment_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    binMoment m t 3 ≤ 4 * ∫ x, Z m t x ^ 3 := by
  classical
  let A := occupiedBins m t
  let b := binCount m t
  let g := binMult m t
  let F := fun k (x : ℝ) => 3*(b k/2)^2*g k x -
      (doubleBin m k).indicator (fun _ => 2*(b k/2)^3) x
  have hi (k : ℕ) : Integrable (F k) := by
    apply ((bin_integrable m t k).const_mul _).sub
    rw [doubleBin,integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hval (k : ℕ) : (∫ x, F k x) = gridWidth m * (b k)^3 / 4 := by
    dsimp only [F]
    have hh : Integrable ((doubleBin m k).indicator (fun _ => 2*(b k/2)^3)) := by
      rw [doubleBin,integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
    rw [integral_sub ((bin_integrable m t k).const_mul _) hh,integral_const_mul,bin_mass,
      integral_indicator_const _ (show MeasurableSet (doubleBin m k) from measurableSet_Icc), smul_eq_mul,
      show volume.real (doubleBin m k) = 2*gridWidth m by
        rw [doubleBin,Real.volume_real_Icc_of_le (by nlinarith only [gridWidth_pos m])]; ring]
    dsimp only [b]; ring
  have hpt (k : ℕ) (x : ℝ) : F k x ≤ (g k x)^3 := by
    by_cases hx : x ∈ doubleBin m k
    · dsimp only [F]; rw [indicator_of_mem hx]
      have h : 0 ≤ g k x + 2*(b k/2) := by have := bin_nonneg m t k x; dsimp [g,b,binCount] at *; positivity
      nlinarith only [mul_nonneg (sq_nonneg (g k x - b k/2)) h]
    · dsimp only [F]; rw [indicator_of_notMem hx,show g k x = 0 from bin_supported m ht k hx]; ring_nf; rfl
  have hpos (x : ℝ) : ∑ k ∈ A, (g k x)^3 ≤ (Z m t x)^3 := by
    rw [Z_eq_bins]
    have lemma' (S : Finset ℕ) : ∑ k ∈ S, (g k x)^3 ≤ (∑ k ∈ S, g k x)^3 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        have hs : 0 ≤ ∑ i ∈ S, g i x := Finset.sum_nonneg fun i _ => bin_nonneg m t i x
        have hk' := bin_nonneg m t k x
        nlinarith only [ih,mul_nonneg (sq_nonneg (g k x)) hs,mul_nonneg (sq_nonneg (∑ i ∈ S, g i x)) hk']
    exact lemma' A
  have hm : (∫ x, ∑ k ∈ A, F k x) ≤ ∫ x, Z m t x ^ 3 :=
    integral_mono (integrable_finsetSum _ fun k _ => hi k) (Z_cube_int m t) fun x =>
      (Finset.sum_le_sum fun k _ => hpt k x).trans (hpos x)
  rw [integral_finsetSum _ (fun k _ => hi k)] at hm
  simp_rw [hval] at hm
  rw [← Finset.sum_div, ← Finset.mul_sum] at hm
  unfold binMoment
  linarith only [hm]

/-- At this slope the true energy and cubic moment control the fraction
of successful addresses, without assuming independence of spatial points. -/
theorem blockSuccess_of_energy_cubic {m : ℕ} (hm : 0 < m) {t d K : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hK : 0 < K) (hE : d*m ≤ energy m t)
    (h3 : (∫ x, Z m t x ^ 3) ≤ K*(m:ℝ)^2) :
    d^2/(256*K) ≤ blockSuccess m t (d*m/8) := by
  let T := d*m/8
  let p := blockSuccess m t T
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hT : 0 < T := by dsimp [T]; positivity
  have he : 2*T ≤ binMoment m t 2 := by
    dsimp [T]; linarith only [energy_le_binMoment m ht,hE,mul_pos hd hm']
  have hc := (blockSuccess_moments m t hT he).trans (mul_le_mul_of_nonneg_left
    ((cubic_binMoment_le m ht).trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    (blockSuccess_mem m t T).1)
  change (d*(m:ℝ)/8)^2 ≤ p*(4*(K*(m:ℝ)^2)) at hc
  apply (div_le_iff₀ (show 0 < 256*K by positivity)).mpr
  change d^2 ≤ p*(256*K)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm')).mp
  linarith only [hc]

/-- Exterior-limit (4) at every finite depth on every angle passing the
two moment cutoffs. The constant 256 improves the stated 512. -/
theorem hit_disjoint_blocks_of_energy_cubic {m : ℕ} (hm : 0 < m) (L s : ℕ) {t d K : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hK : 0 < K) (hE : d*m ≤ energy m t)
    (h3 : (∫ x, Z m t x ^ 3) ≤ K*(m:ℝ)^2) :
    hit t (s+L*m) ≤ 16/(d*m) + (1-d^2/(256*K))^L * hit t s := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hT : 0 < d*(m:ℝ)/8 := by positivity
  have hp := blockSuccess_of_energy_cubic hm ht hd hK hE h3
  refine (hit_disjoint_blocks m L s ht hT).trans (add_le_add ?_ ?_)
  · exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sub_nonneg.mpr (blockSuccess_mem m t _).2) (sub_le_sub_left hp 1) L) (hit_nonneg ht _)

/-- Equation (4) with N as the total depth and the original suffix indexing. -/
theorem exterior_block_support_bound {N m L : ℕ} (hm : 0 < m) (hN : L*m ≤ N) {t d K : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hK : 0 < K) (hE : d*m ≤ energy m t)
    (h3 : (∫ x, Z m t x ^ 3) ≤ K*(m:ℝ)^2) :
    hit t N ≤ 16/(d*m) + (1-d^2/(256*K))^L * hit t (N-L*m) := by
  simpa only [Nat.sub_add_cancel hN] using
    hit_disjoint_blocks_of_energy_cubic hm L (N-L*m) ht hd hK hE h3

end Favard
