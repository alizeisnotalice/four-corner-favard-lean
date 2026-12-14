import Favard.RefinedInverseReal

/-! Uniform weighted short-depth inverse comparison for a real power.
The only weight input is its oscillation on one depth-m angular bin. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

private theorem refined_inverseWeightBin {a b B C : ℝ} (hab : a < b) (hB : 0 ≤ B)
    {W Q : ℝ → ℝ} (hiW : IntegrableOn W (Set.Icc a b)) (hiQ : IntegrableOn Q (Set.Icc a b))
    (hi : IntegrableOn (fun x => W x*Q x) (Set.Icc a b))
    (hW : ∀ x ∈ Set.Icc a b, 0 ≤ W x) (hQ : ∀ x ∈ Set.Icc a b, 0 ≤ Q x)
    (hcomp : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, W x ≤ B*W y)
    (hint : (∫ x in Set.Icc a b, Q x) ≤ C*(b-a)) :
    (∫ x in Set.Icc a b, W x*Q x) ≤ B*C*∫ x in Set.Icc a b, W x := by
  let J := ∫ x in Set.Icc a b, W x*Q x
  have h (y) (hy : y ∈ Set.Icc a b) : J ≤ (B*C*(b-a))*W y := by
    have h₀ := setIntegral_mono_on hi (hiQ.const_mul (B*W y)) measurableSet_Icc
      (fun x hx => mul_le_mul_of_nonneg_right (hcomp x hx y hy) (hQ x hx))
    rw [integral_const_mul] at h₀
    exact (h₀.trans (mul_le_mul_of_nonneg_left hint (mul_nonneg hB (hW y hy)))).trans_eq (by ring)
  have h₁ := setIntegral_mono_on (integrableOn_const (C := J) measure_Icc_lt_top.ne)
    (hiW.const_mul (B*C*(b-a))) measurableSet_Icc h
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul,integral_const_mul] at h₁
  exact (le_of_mul_le_mul_left (a := b-a) (by linarith only [h₁] :
    (b-a)*J ≤ (b-a)*(B*C*∫ x in Set.Icc a b, W x)) (by linarith : 0<b-a))

/-- A real spatial inverse moment controls the angular short ratio for any
slowly varying weight, on any fixed interior parameter interval. -/
theorem refined_inverseWeightedKernel {a d ρ p : ℝ} (ha : 1/3 < a) (had : a < d) (hd : d ≤ 1/2)
    (hρ : 0 ≤ ρ) (hp : 1 ≤ p)
    (hsp : ∀ r ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc a d, ∀ b : ℕ,
      IntegrableOn (fun x => ((relativeProfile b z x)⁻¹)^p) (Set.Icc (-1+r) (1-r)) ∧
      (∫ x in Set.Icc (-1+r) (1-r), ((relativeProfile b z x)⁻¹)^p) ≤ C*ρ^b) :
    ∃ K ≥ 0, ∀ (m b : ℕ), b ≤ m → ∀ {W : ℝ → ℝ}, ContinuousOn W (Set.Icc a d) →
      (∀ z ∈ Set.Icc a d, 0 ≤ W z) → ∀ {U : ℝ}, 0 ≤ U →
      (∀ x ∈ Set.Icc a d, ∀ y ∈ Set.Icc a d, |x-y| ≤ kernelScale m/32 → W x ≤ U*W y) →
      (∫ z in Set.Icc a d, W z*(triangleKernel m z / triangleKernel (m+b) z)^p) ≤
        K*U*ρ^b*(∫ z in Set.Icc a d, W z) := by
  let ε := 6*a-2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let E := 384+1/ε
  have hE : 384 < E := by dsimp [E]; have := one_div_pos.mpr hε; linarith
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
  let V := A+1/(d-a)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hV : 0 ≤ V := add_nonneg hA.le (one_div_nonneg.mpr (sub_nonneg.mpr had.le))
  refine ⟨K*V*C,by positivity,?_⟩
  intro m b hb W hW hW₀ U hU hosc
  let D := Set.Icc a d
  have hz (z) (hzD : z ∈ D) : z ∈ Set.Icc (1/3:ℝ) (1/2) := ⟨ha.le.trans hzD.1,hzD.2.trans hd⟩
  have hzε (z) (hzD : z ∈ D) : |3-6*z| ≤ 1-ε := abs_movingStart_le_of_mem_Icc ⟨hzD.1,hzD.2.trans hd⟩
  have hk (n z) (hzD : z ∈ D) := triangleKernel_pos_of_interior n (hz z hzD) hε (hzε z hzD)
  let Q (z : ℝ) := (triangleKernel m z / triangleKernel (m+b) z)^p
  have hQ₀ (z) (h : z ∈ D) : 0 ≤ Q z := Real.rpow_nonneg (div_nonneg (hk _ _ h).le (hk _ _ h).le) _
  have hQ : ContinuousOn Q D := ((continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
    (fun z h => (hk _ _ h).ne')).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hp))
  have iW := hW.integrableOn_compact (μ := volume) isCompact_Icc
  have iQ := hQ.integrableOn_compact (μ := volume) isCompact_Icc
  have iWQ : IntegrableOn (fun z => W z * Q z) (Set.Icc a d) := (hW.mul hQ).integrableOn_compact (μ := volume) isCompact_Icc
  have hδ := kernelScale_pos m
  have hδ₁ : kernelScale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n,L,x,hL,hLA,hV',h₀,hn,hx,hlen⟩ := relative_equal_bins had hδ hδ₁ hA
  have hwidth : kernelScale m ≤ V*L := (div_le_iff₀ hL).mp hV'
  have h32 : L ≤ kernelScale m/32 := hLA.trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (le_max_left _ _))
  have h8 : L ≤ r*kernelScale m/8 := by
    have h := hLA.trans (div_le_div_of_nonneg_left hδ.le (by positivity : 0<8/r) (le_max_right _ _))
    rwa [div_div_eq_mul_div,mul_comm (kernelScale m) r] at h
  change (∫ z in Set.Icc a d, W z*Q z) ≤ _*(∫ z in Set.Icc a d, W z)
  rw [← relative_sum_bins h₀ hn hx.monotone iWQ, ← relative_sum_bins h₀ hn hx.monotone iW, mul_sum]
  apply sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  let I := Set.Icc (x j) (x (j+1))
  have hlt : x j < x (j+1) := hx (Nat.lt_succ_self j)
  have hID : I ⊆ D := Icc_subset_Icc (h₀ ▸ hx.monotone (Nat.zero_le _)) (hn ▸ hx.monotone hjn)
  have hcI : x j ∈ I := left_mem_Icc.mpr hlt.le
  have hdI (z) (hzI : z ∈ I) : |z-x j| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr hzI.1)]; linarith only [hzI.2,hlen j]
  obtain ⟨hi,hm⟩ := hsp (x j) (hID hcI) b
  have hint := refined_inverseBin_integral m b hp hb measurableSet_Icc (hz _ (hID hcI)) (fun z hzI => hz z (hID hzI))
    hε (hzε _ (hID hcI)) (fun z hzI => hzε z (hID hzI)) hr hr'
    (fun z hzI => (hdI z hzI).trans h32) (fun z hzI => (hdI z hzI).trans h8) hi
  have hzint : (∫ z in I, Q z) ≤ (K*V*C*ρ^b)*(x (j+1)-x j) := by
    rw [hlen j]
    calc
      _ ≤ K*(kernelScale m/4)*(C*ρ^b) := hint.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      _ ≤ K*(V*L)*(C*ρ^b) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hwidth,hδ] : kernelScale m/4 ≤ V*L) hK) (by positivity)
      _ = _ := by ring
  have hcomp (s) (hs : s∈I) (t) (ht : t∈I) : W s ≤ U*W t := by
    have hgap : |s-t| ≤ L := abs_le.mpr ⟨by linarith [hs.1,ht.2,hlen j],by linarith [ht.1,hs.2,hlen j]⟩
    exact hosc s (hID hs) t (hID ht) (hgap.trans h32)
  have h := refined_inverseWeightBin hlt hU (iW.mono_set hID) (iQ.mono_set hID) (iWQ.mono_set hID)
    (fun z h => hW₀ z (hID h)) (fun z h => hQ₀ z (hID h)) hcomp hzint
  exact h.trans_eq (by ring)

end Favard
#print axioms Favard.refined_inverseWeightedKernel
