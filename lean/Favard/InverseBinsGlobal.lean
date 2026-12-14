import Favard.InverseBinsIntegral

/-! Uniform weighted angular estimate from the local spatial negative moment. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

/-- Freeze the weight by pairwise comparison, integrating the comparison over its reference point. -/
private theorem weight_bin {a d B C : ℝ} (had : a<d) (hB : 0 ≤ B)
    {W Q : ℝ → ℝ} (hiW : IntegrableOn W (Icc a d)) (hiQ : IntegrableOn Q (Icc a d))
    (hi : IntegrableOn (fun x => W x*Q x) (Icc a d))
    (hW : ∀ x ∈ Icc a d, 0 ≤ W x) (hQ : ∀ x ∈ Icc a d, 0 ≤ Q x)
    (hcomp : ∀ x ∈ Icc a d, ∀ y ∈ Icc a d, W x ≤ B*W y)
    (hint : (∫ x in Icc a d, Q x) ≤ C*(d-a)) :
    (∫ x in Icc a d, W x*Q x) ≤ B*C*∫ x in Icc a d, W x := by
  let J := ∫ x in Icc a d, W x*Q x
  have h (y) (hy : y ∈ Icc a d) : J ≤ (B*C*(d-a))*W y := by
    have h₀ := setIntegral_mono_on hi (hiQ.const_mul (B*W y)) measurableSet_Icc
      (fun x hx => mul_le_mul_of_nonneg_right (hcomp x hx y hy) (hQ x hx))
    rw [integral_const_mul] at h₀
    exact (h₀.trans (mul_le_mul_of_nonneg_left hint (mul_nonneg hB (hW y hy)))).trans_eq (by ring)
  have h₁ := setIntegral_mono_on (integrableOn_const (C := J) measure_Icc_lt_top.ne)
    (hiW.const_mul (B*C*(d-a))) measurableSet_Icc h
  rw [setIntegral_const,Real.volume_real_Icc_of_le had.le,smul_eq_mul,integral_const_mul] at h₁
  exact (le_of_mul_le_mul_left (a := d-a) (by linarith only [h₁] :
    (d-a)*J ≤ (d-a)*(B*C*∫ x in Icc a d, W x)) (by linarith : 0<d-a))

private theorem weight_nonneg (m : ℕ) {z ε : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0<ε) (hzε : |3-6*z| ≤ 1-ε) : 0 ≤ trianglePrefixRatio m z :=
  div_nonneg (le_max_of_le_left zero_le_one) (triangleKernel_pos_of_interior m hz hε hzε).le

/-- Transfer a spatial inverse moment on an interior parameter interval.
All angular weights and both rates are those of the actual finite kernel. -/
theorem inverseBins_global {a d ρ : ℝ} (ha : 1/3 < a) (had : a<d) (hd : d≤1/2)
    (hρ : 0≤ρ) (p : ℕ)
    (hsp : ∀ r ∈ Ioo (0:ℝ) 1, ∃ C≥0, ∀ z∈Icc a d, ∀ b : ℕ,
      IntegrableOn (fun x => (relativeProfile b z x)⁻¹^p) (Icc (-1+r) (1-r)) ∧
      (∫ x in Icc (-1+r) (1-r), (relativeProfile b z x)⁻¹^p) ≤ C*ρ^b) :
    ∃ C≥0, ∀ (m b v : ℕ), b≤m → v≤p →
      (∫ z in Icc a d, trianglePrefixRatio m z ^v * (triangleKernel m z / triangleKernel (m+b) z)^p) ≤
        C*ρ^b*(∫ z in Icc a d, trianglePrefixRatio m z ^v) := by
  let ε := 6*a-2
  have hε : 0<ε := by dsimp [ε]; linarith
  let E := 384+1/ε
  have hE : 384<E := by dsimp [E]; have := one_div_pos.mpr hε; linarith
  let r := 1/(8*E)
  have hr : 0<r := by dsimp [r]; apply one_div_pos.mpr; linarith
  have hr₁ : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith : 0<8*E)]; linarith
  have hr' : 2*r*(384+1/ε) ≤ 1/2 := by
    change 2*(1/(8*E))*E ≤ 1/2
    field_simp [show 0<E by linarith]; linarith
  obtain ⟨C,hC,hsp⟩ := hsp r ⟨hr,hr₁⟩
  let A := max 32 (8/r)
  have hA : 0<A := (show (0:ℝ)<32 by norm_num).trans_le (le_max_left _ _)
  let K := (2*Real.exp E*Real.exp (384+1/r))^p
  let B := (Real.exp E ^ 2)^p
  let U := A+1/(d-a)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU : 0 ≤ U := add_nonneg hA.le (one_div_nonneg.mpr (sub_nonneg.mpr had.le))
  refine ⟨B*(K*U*C),by positivity,?_⟩
  intro m b v hb hv
  let D := Icc a d
  have hz (z) (hzD : z ∈ D) : z ∈ Icc (1/3:ℝ) (1/2) := ⟨ha.le.trans hzD.1,hzD.2.trans hd⟩
  have hzε (z) (hzD : z ∈ D) : |3-6*z| ≤ 1-ε :=
    abs_movingStart_le_of_mem_Icc ⟨hzD.1,hzD.2.trans hd⟩
  have hk (n z) (hzD : z ∈ D) := triangleKernel_pos_of_interior n (hz z hzD) hε (hzε z hzD)
  let W (z : ℝ) := trianglePrefixRatio m z ^ v
  let Q (z : ℝ) := (triangleKernel m z / triangleKernel (m+b) z)^p
  have Wnn (z) (h : z ∈ D) : 0 ≤ W z := pow_nonneg (weight_nonneg m (hz z h) hε (hzε z h)) _
  have Qnn (z) (h : z ∈ D) : 0 ≤ Q z := pow_nonneg (div_nonneg (hk _ _ h).le (hk _ _ h).le) _
  have Wc : ContinuousOn W D := by
    apply ContinuousOn.pow
    apply ContinuousOn.div _ (continuous_triangleKernel _).continuousOn (fun z h => (hk _ _ h).ne')
    apply Continuous.continuousOn
    exact continuous_const.sup (Continuous.finset_sup'_apply _ (fun i _ => continuous_triangleKernel i))
  have Qc : ContinuousOn Q D := ((continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
    (fun z h => (hk _ _ h).ne')).pow _
  have iW := Wc.integrableOn_compact (μ := volume) isCompact_Icc
  have iQ := Qc.integrableOn_compact (μ := volume) isCompact_Icc
  have iWQ : IntegrableOn (fun z => W z * Q z) (Icc a d) := (Wc.mul Qc).integrableOn_compact (μ := volume) isCompact_Icc
  have hδ := kernelScale_pos m
  have hδ₁ : kernelScale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n,L,x,hL,hLA,hU',h₀,hn,hx,hlen⟩ := relative_equal_bins had hδ hδ₁ hA
  have hwidth : kernelScale m ≤ U*L := (div_le_iff₀ hL).mp hU'
  have h32 : L ≤ kernelScale m/32 :=
    hLA.trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (le_max_left _ _))
  have h8 : L ≤ r*kernelScale m/8 := by
    have h := hLA.trans (div_le_div_of_nonneg_left hδ.le (by positivity : 0<8/r) (le_max_right _ _))
    rwa [div_div_eq_mul_div, mul_comm (kernelScale m) r] at h
  change (∫ z in Icc a d, W z*Q z) ≤ _*(∫ z in Icc a d, W z)
  rw [← relative_sum_bins h₀ hn hx.monotone iWQ, ← relative_sum_bins h₀ hn hx.monotone iW, mul_sum]
  apply sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  let I := Icc (x j) (x (j+1))
  have hlt : x j < x (j+1) := hx (Nat.lt_succ_self j)
  have hID : I ⊆ D := Icc_subset_Icc (h₀ ▸ hx.monotone (Nat.zero_le _)) (hn ▸ hx.monotone hjn)
  have hcI : x j ∈ I := left_mem_Icc.mpr hlt.le
  have hdI (z) (hzI : z ∈ I) : |z-x j| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr hzI.1)]; linarith only [hzI.2,hlen j]
  obtain ⟨hi,hm⟩ := hsp (x j) (hID hcI) b
  have hint := inverseBins_integral m b p hb measurableSet_Icc (hz _ (hID hcI)) (fun z hzI => hz z (hID hzI))
    hε (hzε _ (hID hcI)) (fun z hzI => hzε z (hID hzI)) hr hr'
    (fun z hzI => (hdI z hzI).trans h32) (fun z hzI => (hdI z hzI).trans h8) hi
  have hzint : (∫ z in I, Q z) ≤ (K*U*C*ρ^b)*(x (j+1)-x j) := by
    rw [hlen j]
    calc
      _ ≤ K*(kernelScale m/4)*(C*ρ^b) := hint.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      _ ≤ K*(U*L)*(C*ρ^b) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hwidth,hδ] : kernelScale m/4 ≤ U*L) hK) (by positivity)
      _ = _ := by ring
  have hcomp (s) (hs : s∈I) (t) (ht : t∈I) : W s ≤ B*W t := by
    have hgap : |s-t| ≤ L := abs_le.mpr ⟨by linarith [hs.1,ht.2,hlen j],by linarith [ht.1,hs.2,hlen j]⟩
    have hh := trianglePrefixRatio_le_of_bin m (hz t (hID ht)) (hz s (hID hs)) hε
      (hzε _ (hID ht)) (hzε _ (hID hs)) (hgap.trans h32)
    have hfac : E*(8*|s-t|/kernelScale m) ≤ E := by
      have h := mul_le_mul_of_nonneg_left (show 8*|s-t|/kernelScale m ≤ 1 from
        (div_le_iff₀ hδ).mpr (by linarith only [hgap,h32,hδ])) (show 0≤E by linarith)
      simpa using h
    have hT := weight_nonneg m (hz t (hID ht)) hε (hzε _ (hID ht))
    have h₁ := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr hfac) 2) hT)
    have h₂ := pow_le_pow_left₀ (weight_nonneg m (hz s (hID hs)) hε (hzε _ (hID hs))) h₁ v
    rw [mul_pow] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_pow₀ (Real.one_le_exp (by linarith : 0 ≤ E))) hv) (Wnn t (hID ht)))
  have h := weight_bin hlt hB (iW.mono_set hID) (iQ.mono_set hID) (iWQ.mono_set hID)
    (fun z h => Wnn z (hID h)) (fun z h => Qnn z (hID h)) hcomp hzint
  exact h.trans_eq (by ring)

/-- Integrability of the spatial negative power on closed interior intervals
follows from the positive continuous transfer profile. -/
theorem inverseBins_global_of_bound {a d ρ : ℝ} (ha : 1/3 < a) (had : a<d) (hd : d≤1/2)
    (hρ : 0≤ρ) (p : ℕ)
    (hsp : ∀ r ∈ Ioo (0:ℝ) 1, ∃ C≥0, ∀ z∈Icc a d, ∀ b : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile b z x)⁻¹^p) ≤ C*ρ^b) :
    ∃ C≥0, ∀ (m b v : ℕ), b≤m → v≤p →
      (∫ z in Icc a d, trianglePrefixRatio m z ^v * (triangleKernel m z / triangleKernel (m+b) z)^p) ≤
        C*ρ^b*(∫ z in Icc a d, trianglePrefixRatio m z ^v) := by
  apply inverseBins_global ha had hd hρ p
  intro r hr
  obtain ⟨C,hC,h⟩ := hsp r hr
  refine ⟨C,hC,?_⟩
  intro z hz b
  refine ⟨?_,h z hz b⟩
  have hc : Continuous (relativeProfile b z) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (fun s => relativeProfile b z s) x
    simp_rw [relativeProfile_eq_sum]
    unfold relativeTerminal tent
    fun_prop
  have hpos (x) (hx : x ∈ Icc (-1+r) (1-r)) : relativeProfile b z x ≠ 0 :=
    (relativeProfile_pos b ⟨ha.le.trans hz.1,hz.2.trans hd⟩ hr.1
      (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)).ne'
  exact ((hc.continuousOn.inv₀ hpos).pow p).integrableOn_compact isCompact_Icc

end Favard
