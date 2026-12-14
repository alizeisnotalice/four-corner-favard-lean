import Favard.SignedChangeEndpointEstimate

/-! Geometric summation of the angular endpoint estimate and the signed
covariance decomposition. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 1200000

private theorem sqrt_changeScale_div {b : ℝ} (hb : 0 < b) (i d : ℕ) :
    Real.sqrt (changeScale (i+d)/b) =
      Real.sqrt (changeScale i/b)*(1/2:ℝ)^d := by
  have h (n : ℕ) : changeScale n = ((1/2:ℝ)^n)^2 := by
    unfold changeScale
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num,div_pow,one_pow]
  rw [h (i+d),pow_add,mul_pow,show ((1/2:ℝ)^i)^2*((1/2:ℝ)^d)^2/b =
      (((1/2:ℝ)^i)^2/b)*((1/2:ℝ)^d)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),← h i]

private theorem geometric_half_sum_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1/2:ℝ)^i ≤ 2 := by
  have h : (∑ i ∈ Finset.range n, (1/2:ℝ)^i) + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]; linarith only [ih]
  linarith only [h, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

private theorem truncated_scale_sum_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ Finset.range n, if changeScale i ≤ 32*b then Real.sqrt (changeScale i/b) else 0) ≤ 12 := by
  classical
  let S := (Finset.range n).filter fun i => changeScale i ≤ 32*b
  rw [← Finset.sum_filter]
  change ∑ i ∈ S, Real.sqrt (changeScale i/b) ≤ 12
  by_cases hS : S.Nonempty
  · let k := S.min' hS
    have hk := S.min'_mem hS
    have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hkS : changeScale k ≤ 32*b := (Finset.mem_filter.mp hk).2
    have hkbd : Real.sqrt (changeScale k/b) ≤ 6 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,(div_le_iff₀ hb).mpr (by nlinarith only [hkS,hb])⟩
    let F := Finset.Ico k n
    have hsub : S ⊆ F := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨S.min'_le _ hi,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
    have hsum : (∑ i ∈ F, Real.sqrt (changeScale i/b)) =
        Real.sqrt (changeScale k/b)*(∑ j ∈ Finset.range (n-k), (1/2:ℝ)^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun i _ => i-k)
      · intro i hi
        have hii := Finset.mem_Ico.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj he
        have hii := Finset.mem_Ico.mp hi
        have hjj := Finset.mem_Ico.mp hj
        omega
      · intro j hj
        exact ⟨k+j, Finset.mem_Ico.mpr ⟨by omega,by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro i hi
        have hii := Finset.mem_Ico.mp hi
        rw [← sqrt_changeScale_div hb,add_tsub_cancel_of_le hii.1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)).trans ?_
    rw [hsum]
    nlinarith only [mul_le_mul hkbd (geometric_half_sum_le (n-k))
      (Finset.sum_nonneg (fun _ _ => by positivity)) (show (0:ℝ) ≤ 6 by norm_num)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    norm_num

/-- Geometric budget for the divergent part of the signed covariance,
with the original normalizing divisor on every shell subinterval. -/
theorem signedEndpointPair_angular_sum (n d : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    (∑ i ∈ Finset.range n, |∫ p in Ioc u v, g p*signedEndpointPair i (i+d) (signedSlope p)|) ≤
      1200000000*b^4*(1/2:ℝ)^d := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, if changeScale i ≤ 32*b then
        100000000*b^4*Real.sqrt (changeScale (i+d)/b) else 0 := by
      exact Finset.sum_le_sum fun i _ => signedEndpointPair_angular_bound i (i+d) hb hb' hu huv hv (by omega) hg hgI hLip
    _ = (100000000*b^4*(1/2:ℝ)^d)*(∑ i ∈ Finset.range n,
        if changeScale i ≤ 32*b then Real.sqrt (changeScale i/b) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · rw [sqrt_changeScale_div hb]; ring
      · ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (truncated_scale_sum_le hb n) (show 0 ≤ 100000000*b^4*(1/2:ℝ)^d by positivity)
      linarith only [h]


def angularSignedCovariance (i j : ℕ) (b u v : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ p in Ioc u v, g p*signedCovariance i j (signedSlope p))/b

def angularSignedAncestor (d : ℕ) (b u v : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ p in Ioc u v, g p*signedAncestor d (signedSlope p))/b

private theorem integrableOn_angular_endpoint (l m : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    IntegrableOn (fun p => g p*signedEndpointPair l m (signedSlope p)) (Ioc u v) := by
  have hi (i j : ℕ) : IntegrableOn (fun p => g p*changeWordPair l m i j p) (Ioc u v) := by
    refine Measure.integrableOn_of_bounded (M:=25) measure_Ioc_lt_top.ne
      (hg.mul (measurable_changeWordPair _ _ _ _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    change |g p*changeWordPair l m i j p| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgI _ hp)).trans
      (changeWordPair_bound _ _ _ _ (by linarith [hp.1]) (by linarith [hp.2]))
  refine (integrable_finsetSum (shellChangeLabels l b)
    (fun i _ => integrable_finsetSum (shellChangeLabels m b) (fun j _ => hi i j))).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
  change (∑ i ∈ shellChangeLabels l b, ∑ j ∈ shellChangeLabels m b, g p*changeWordPair l m i j p) = _
  rw [signedEndpointPair_eq_words l m hb hb' ⟨hu.trans hp.1.le,hp.2.trans hv⟩]
  simp only [Finset.mul_sum]

private theorem slope_shell_spec {u v b p : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hu : b ≤ u) (hv : v ≤ 2*b) (hp : p ∈ Ioc u v) :
    1/2 ≤ signedSlope p ∧ signedSlope p ≤ 1 ∧ tilt (signedSlope p) = p :=
  signedSlope_spec (hb.le.trans (hu.trans hp.1.le)) (by linarith only [hp.2,hv,hb'])

private theorem integrableOn_angular_ancestor (d : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    IntegrableOn (fun p => g p*signedAncestor d (signedSlope p)) (Ioc u v) := by
  have hm : Measurable signedSlope := by unfold signedSlope; fun_prop
  refine Measure.integrableOn_of_bounded (M:=1) measure_Ioc_lt_top.ne
    (hg.mul ((measurable_signedAncestor d).comp hm)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
  have hs := slope_shell_spec hb hb' hu hv hp
  have hp₀ : 0 ≤ p := by linarith only [hb,hu,hp.1]
  have hp₁ : p ≤ 1/4 := by linarith only [hb',hv,hp.2]
  change |g p*signedAncestor d (signedSlope p)| ≤ _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hgI _ hp)).trans ?_
  cases d with
  | zero => rw [signedAncestor,hs.2.2,abs_of_nonneg (by positivity)]; linarith only [hp₁]
  | succ d =>
    have h := (Finset.single_le_sum (f:= fun j => |signedAncestor (j+1) (signedSlope p)|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ d)).trans (signedAncestor_sum_le _ hs.1 hs.2.1)
    rw [hs.2.2] at h
    have hsq := pow_le_pow_left₀ hp₀ hp₁ 2
    linarith only [h,hsq]

/-- Uniform error for each lag after removing its exact common-ancestor term. -/
theorem angularSignedCovariance_sub_ancestor (i d : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |angularSignedCovariance i (i+d) b u v g-angularSignedAncestor d b u v g| ≤
      600000000*b^3*(1/2:ℝ)^d := by
  let A := fun p => g p*signedAncestor d (signedSlope p)
  let B := fun l p => g p*signedEndpointPair l (l+d) (signedSlope p)
  have hEq : (∫ p in Ioc u v, g p*signedCovariance i (i+d) (signedSlope p)) =
      (∫ p in Ioc u v, A p) + (1/2:ℝ)*∑ l ∈ Finset.range i, ∫ p in Ioc u v, B l p := by
    calc
      _ = ∫ p in Ioc u v, A p + (1/2:ℝ)*∑ l ∈ Finset.range i, B l p := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro p hp
        have hs := slope_shell_spec hb hb' hu hv hp
        change g p*signedCovariance i (i+d) (signedSlope p) = _
        rw [signedCovariance_decomposition i d hs.1 hs.2.1]
        simp only [A,B,← Finset.mul_sum]
        ring
      _ = _ := by
        have hB (l : ℕ) : IntegrableOn (B l) (Ioc u v) :=
          integrableOn_angular_endpoint l (l+d) hb hb' hu hv hg hgI
        rw [integral_add (integrableOn_angular_ancestor d hb hb' hu hv hg hgI)
          ((integrable_finsetSum _ (fun l _ => hB l)).const_mul _),
          integral_const_mul, integral_finsetSum _ (fun l _ => hB l)]
  unfold angularSignedCovariance angularSignedAncestor
  change |(∫ p in Ioc u v, g p*signedCovariance i (i+d) (signedSlope p))/b-(∫ p in Ioc u v, A p)/b| ≤ _
  rw [hEq,show ((∫ p in Ioc u v, A p) + (1/2:ℝ)*∑ l ∈ Finset.range i, ∫ p in Ioc u v, B l p)/b -
      (∫ p in Ioc u v, A p)/b = ((1/2:ℝ)*∑ l ∈ Finset.range i, ∫ p in Ioc u v, B l p)/b by ring,
    abs_div,abs_of_pos hb,div_le_iff₀ hb,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have H := (Finset.abs_sum_le_sum_abs (fun l => ∫ p in Ioc u v, B l p) (Finset.range i)).trans
    (signedEndpointPair_angular_sum i d hb hb' hu huv hv hg hgI hLip)
  nlinarith only [H]

/-- Diagonal part of the signed-increment shell estimate, with slope weights. -/
theorem angularSignedCovariance_diag (i : ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |angularSignedCovariance i i b u v g-(∫ p in Ioc u v, 2*p*g p)/b| ≤ 600000000*b^3 := by
  have he : angularSignedAncestor 0 b u v g = (∫ p in Ioc u v, 2*p*g p)/b := by
    unfold angularSignedAncestor
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro p hp
    change g p*signedAncestor 0 (signedSlope p) = 2*p*g p
    rw [signedAncestor,(slope_shell_spec hb hb' hu hv hp).2.2]
    ring
  simpa only [he,Nat.add_zero,pow_zero,mul_one] using
    angularSignedCovariance_sub_ancestor i 0 hb hb' hu huv hv hg hgI hLip

/-- One common summable envelope suffices for every starting depth. -/
theorem angularSignedCovariance_offdiag_majorant {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    ∃ M : ℕ → ℝ, (∀ d, 0 ≤ M d) ∧ (∀ i d, |angularSignedCovariance i (i+(d+1)) b u v g| ≤ M d) ∧
      Summable M ∧ (∑' d, M d) ≤ 200000000*b^2 := by
  let M (d : ℕ) := |angularSignedAncestor (d+1) b u v g| + 600000000*b^3*(1/2:ℝ)^(d+1)
  have hM (d : ℕ) : 0 ≤ M d := by unfold M; positivity
  have hsum (N : ℕ) : ∑ d ∈ Finset.range N, M d ≤ 200000000*b^2 := by
    have ha := signedAncestor_p_shell N hb hb' hu huv hv hg hgI
    unfold M
    rw [Finset.sum_add_distrib]
    have hpow (d : ℕ) : (600000000:ℝ)*b^3*(1/2:ℝ)^(d+1) =
        ((600000000:ℝ)*b^3*(1/2))*(1/2:ℝ)^d := by rw [pow_succ]; ring
    simp_rw [hpow, ← Finset.mul_sum]
    have hn := geometric_half_sum_le N
    have h₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ (600000000:ℝ)*b^3*(1/2) by positivity)
    have h₂ : b^3 ≤ (1/8:ℝ)*b^2 := by nlinarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg b)]
    change ∑ d ∈ Finset.range N, |(∫ p in Ioc u v, g p*signedAncestor (d+1) (signedSlope p))/b| ≤ _ at ha
    unfold angularSignedAncestor
    nlinarith only [ha,h₁,h₂,sq_nonneg b]
  refine ⟨M,hM,?_,summable_of_sum_range_le hM hsum,Real.tsum_le_of_sum_range_le hM hsum⟩
  intro i d
  have h := angularSignedCovariance_sub_ancestor i (d+1) hb hb' hu huv hv hg hgI hLip
  unfold M
  linarith only [h,abs_sub_abs_le_abs_sub (angularSignedCovariance i (i+(d+1)) b u v g)
    (angularSignedAncestor (d+1) b u v g)]

/-- The majorant can be summed in the lag before choosing any starting
depth, which gives the uniform off-diagonal part of (1). -/
theorem angularSignedCovariance_offdiag_sum (N : ℕ) (i : ℕ → ℕ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    ∑ d ∈ Finset.range N, |angularSignedCovariance (i d) (i d+(d+1)) b u v g| ≤ 200000000*b^2 := by
  obtain ⟨M,hM,hA,hsm,ht⟩ := angularSignedCovariance_offdiag_majorant hb hb' hu huv hv hg hgI hLip
  exact (Finset.sum_le_sum (fun d _ => hA (i d) d)).trans
    ((hsm.sum_le_tsum (Finset.range N) (fun d _ => hM d)).trans ht)


theorem angularSignedCovariance_comm (i j : ℕ) (b u v : ℝ) (g : ℝ → ℝ) :
    angularSignedCovariance i j b u v g = angularSignedCovariance j i b u v g := by
  unfold angularSignedCovariance
  simp only [signedCovariance_comm i j]

private theorem sum_reindex_le {F : Finset ℕ} {n : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    {e : ℕ → ℕ} (he : ∀ j ∈ F, e j < n) (hi : Set.InjOn e (↑F : Set ℕ)) :
    (∑ j ∈ F, f (e j)) ≤ ∑ j ∈ Finset.range n, f j := by
  classical
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (he k hk)) (fun j _ _ => hf j)

/-- Absolute row budget on a finite depth window for the covariance matrix
after subtracting the leading diagonal. -/
theorem angularSignedCovariance_row_bound (n i : ℕ) (hi : i < n) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    (∑ j ∈ Finset.range n, |angularSignedCovariance i j b u v g -
      (if i=j then (∫ p in Ioc u v, 2*p*g p)/b else 0)|) ≤ 475000000*b^2 := by
  classical
  let D := (∫ p in Ioc u v, 2*p*g p)/b
  let A (j k : ℕ) := angularSignedCovariance j k b u v g
  let F := Finset.range n
  let L := F.filter fun j => j < i
  let R := F.filter fun j => i < j
  have hleft : (∑ j ∈ L, |A i j|) ≤ 200000000*b^2 := by
    let f (d : ℕ) := |A (i-(d+1)) (i-(d+1)+(d+1))|
    have he (j : ℕ) (hj : j ∈ L) : f (i-j-1) = |A i j| := by
      have hlt := (Finset.mem_filter.mp hj).2
      have h₁ : i-(i-j-1+1) = j := by omega
      have h₂ : j+(i-j-1+1) = i := by omega
      simp only [f,h₁,h₂]
      exact congrArg abs (angularSignedCovariance_comm j i b u v g)
    rw [Finset.sum_congr rfl (fun j hj => (he j hj).symm)]
    exact (sum_reindex_le (f:=f) (e:=fun j => i-j-1) (fun _ => abs_nonneg _)
      (fun j hj => by omega) (fun j hj k hk heq => by
        have hj' := (Finset.mem_filter.mp (show j ∈ L from hj)).2
        have hk' := (Finset.mem_filter.mp (show k ∈ L from hk)).2
        change i-j-1 = i-k-1 at heq
        omega)).trans (angularSignedCovariance_offdiag_sum n (fun d => i-(d+1)) hb hb' hu huv hv hg hgI hLip)
  have hright : (∑ j ∈ R, |A i j|) ≤ 200000000*b^2 := by
    let f (d : ℕ) := |A i (i+(d+1))|
    have he (j : ℕ) (hj : j ∈ R) : f (j-i-1) = |A i j| := by
      have hlt := (Finset.mem_filter.mp hj).2
      have h₁ : i+(j-i-1+1) = j := by omega
      simp only [f,h₁]
    rw [Finset.sum_congr rfl (fun j hj => (he j hj).symm)]
    exact (sum_reindex_le (f:=f) (e:=fun j => j-i-1) (fun _ => abs_nonneg _)
      (fun j hj => by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
      (fun j hj k hk heq => by
        have hj' := (Finset.mem_filter.mp (show j ∈ R from hj)).2
        have hk' := (Finset.mem_filter.mp (show k ∈ R from hk)).2
        change j-i-1 = k-i-1 at heq
        omega)).trans (angularSignedCovariance_offdiag_sum n (fun _ => i) hb hb' hu huv hv hg hgI hLip)
  have hdiag : |A i i-D| ≤ 600000000*b^3 := angularSignedCovariance_diag i hb hb' hu huv hv hg hgI hLip
  have hsplit : (F.filter fun j => ¬i=j) = L ∪ R := by
    ext j
    simp only [F,L,R,Finset.mem_union,Finset.mem_filter,Finset.mem_range]
    omega
  have hdisj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    omega
  change ∑ j ∈ F, |A i j - (if i=j then D else 0)| ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j => i=j), hsplit,
    Finset.filter_eq, if_pos (Finset.mem_range.mpr hi),Finset.sum_singleton,if_pos rfl,
    Finset.sum_union hdisj]
  have hL : (∑ j ∈ L, |A i j - (if i=j then D else 0)|) = ∑ j ∈ L, |A i j| := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := (Finset.mem_filter.mp hj).2.ne.symm
    rw [if_neg hne,sub_zero]
  have hR : (∑ j ∈ R, |A i j - (if i=j then D else 0)|) = ∑ j ∈ R, |A i j| := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    rw [if_neg hne,sub_zero]
  rw [hL,hR]
  have h₂ : b^3 ≤ (1/8:ℝ)*b^2 := by nlinarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg b)]
  linarith only [hleft,hright,hdiag,h₂]

end Favard
