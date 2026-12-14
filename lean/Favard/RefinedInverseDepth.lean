import Favard.RefinedDepthGrowth
import Favard.RefinedRateMoment
import Favard.RefinedMomentTests
import Favard.DualSpatial

/-! The long weighted angular inverse moment (smooth-spectrum (7)) and the
unweighted short inverse budget. The certificate coverage is a parameter. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- Uniform spatial inverse input in the normalized coordinate of the
selected compact slope interval. -/
def refinedSpatialInverseInput (a b : ℝ) : Prop :=
  ∀ e ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
    IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^refinedP) (Set.Icc (-1+e) (1-e)) ∧
    (∫ x in Set.Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^refinedP) ≤ C*refinedRho^n

/-- Convert the spatial certificate expression `frozenTail` to the short
angular comparison's exact transfer profile, with its original constant. -/
theorem refinedSpatialInverseInput_of_frozen {a b : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (h : ∀ e ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      IntegrableOn (fun x => ((frozenTail n z x)⁻¹)^refinedP) (Set.Icc (-1+e) (1-e)) ∧
      (∫ x in Set.Icc (-1+e) (1-e), ((frozenTail n z x)⁻¹)^refinedP) ≤ C*refinedRho^n) :
    refinedSpatialInverseInput a b := by
  intro e he
  obtain ⟨C,hC,h⟩ := h e he
  refine ⟨C,hC,fun z hz n => ?_⟩
  have hz' : z < 1 := lt_of_le_of_lt (hz.2.trans (compact_slope_endpoints ha hab hb).2.2) (by norm_num)
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z := DualSpatial.transferProfile_eq_frozenTail n hz'
  simpa only [hfun] using h z hz n

private theorem refined_inversePos {a b U : ℝ} (ha : 1/2<a) (hb : b≤1) (hU : 1≤U)
    {d : ℕ → ℝ → ℝ} (hc : ∀ t ∈ Set.Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (t : ℝ) (ht : t ∈ Set.Icc a b) (j : ℕ) : 0 < d j t :=
  pos_of_mul_pos_right ((energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).trans_le (hc t ht j).1)
    (zero_le_one.trans hU)

private theorem refined_diagonal_smoothRpow {a b U : ℝ} (ha : 1/2<a) (hab : a≤b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Set.Icc a b))
    (hc : ∀ t ∈ Set.Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t) :
    ∃ C ≥ 0, ∀ i, (∫ t in Set.Ioc a b, d i t ^ refinedR) ≤
      C*((3/2:ℝ)^(refinedR-21/20))^i := by
  obtain ⟨V,hV,hVbound⟩ := refined_rate_moment
  let r₀ : ℝ := 21/20
  let e : ℝ := refinedR-r₀
  let A : ℝ := 21/2
  have hr₀ : 0 ≤ r₀ := by dsimp [r₀]; norm_num
  have he : 0 ≤ e := by dsimp [e,r₀,refinedR]; norm_num
  have hU₀ := zero_le_one.trans hU
  refine ⟨U^r₀*(U*A)^e*V,by positivity,fun i => ?_⟩
  let M := U^r₀*(U*A)^e*((3/2:ℝ)^e)^i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcont (p : ℝ) (hp : 0 ≤ p) : ContinuousOn (fun t => (energyIncrement i t)^p) (Set.Icc (1/2:ℝ) 1) :=
    (continuousOn_energyIncrement i).rpow_const (fun _ _ => Or.inr hp)
  have hI := (hcont _ hr₀).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1/2:ℝ)≤1) |>.1
  have hsub : Set.Ioc a b ⊆ Set.Ioc (1/2:ℝ) 1 := fun _ ht => ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hR : 0 ≤ refinedR := by norm_num [refinedR]
  have hI' := ((hd i).rpow_const (fun _ _ => Or.inr hR)).intervalIntegrable_of_Icc (μ := volume) hab |>.1
  have hpt (t : ℝ) (ht : t ∈ Set.Ioc a b) : (d i t)^refinedR ≤ M*(energyIncrement i t)^r₀ := by
    have ht' := hsub ht
    have hpos := (refined_inversePos ha hb hU hc t (Ioc_subset_Icc_self ht) i).le
    have hE := (energyIncrement_pos i ht'.1 ht'.2).le
    have hcomp := (hc t (Ioc_subset_Icc_self ht) i).2
    have hi₀ := Real.rpow_le_rpow hpos hcomp hr₀
    have hi₁ := Real.rpow_le_rpow hpos (hcomp.trans (mul_le_mul_of_nonneg_left (refined_rate_cap i ht') hU₀)) he
    rw [Real.mul_rpow hU₀ hE] at hi₀
    rw [Real.mul_rpow hU₀ (by positivity),Real.mul_rpow (by positivity : 0≤A) (by positivity),
      ← Real.rpow_pow_comm (by norm_num : 0≤(3/2:ℝ))] at hi₁
    have heq : (d i t)^refinedR = (d i t)^r₀*(d i t)^e := by
      rw [← Real.rpow_add_of_nonneg hpos hr₀ he]
      congr 1
      dsimp [e]; ring
    rw [heq]
    exact (mul_le_mul hi₀ hi₁ (Real.rpow_nonneg hpos _) (by positivity)).trans_eq (by
      dsimp [M]; rw [Real.mul_rpow hU₀ (by positivity : 0≤A)]; ring)
  have hm := setIntegral_mono_on hI' ((hI.mono_set hsub).const_mul M) measurableSet_Ioc hpt
  rw [integral_const_mul] at hm
  have heI : (∫ t in Set.Ioc a b, (energyIncrement i t)^r₀) ≤ V :=
    (setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      Real.rpow_nonneg (energyIncrement_pos i ht.1 ht.2).le _) (ae_of_all _ fun _ ht => hsub ht)).trans (hVbound i)
  exact (hm.trans (mul_le_mul_of_nonneg_left heI hM)).trans_eq (by dsimp [M,e,r₀]; ring)

/-- Equation (7) at the exact exponents and the original slope measure. All
short comparisons are deduced from `refinedSpatialInverseInput`. -/
theorem refined_long_inverse_of_spatial {a b U : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Set.Icc a b))
    (hc : ∀ t ∈ Set.Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b) :
    ∃ D : ℕ, ∃ C ≥ 0, ∀ i m : ℕ, i ≤ m →
      refinedTest (volume.restrict (Set.Ioc a b)) (fun t => (smoothQ d i m t)^refinedP*(d i t)^refinedR)
        (C*refinedInverseQuota (((m:ℝ)+1)^D) m i) := by
  have hp : 1 ≤ refinedP := by norm_num [refinedP]
  have hr : 0 ≤ refinedR := by norm_num [refinedR]
  have hρ : 0 < refinedRho := by norm_num [refinedRho]
  obtain ⟨S,hS,hs⟩ := refined_short_smoothSlope ha hab hb hρ.le hp hr hU hd hc hsp
  obtain ⟨V,hV,hDiag⟩ := refined_diagonal_smoothRpow ha hab.le hb hU hd hc
  let J := Set.Ioc a b
  let μ := volume.restrict J
  let F (i m : ℕ) := ∫ t in J, refinedInverseWeight d refinedP refinedR i m t
  have hPos := refined_inversePos ha hb hU hc
  have hcont (i m : ℕ) := refined_inverseWeight_continuous (zero_le_one.trans hp) hr hd hPos i m
  have hInt (i m : ℕ) : IntegrableOn (refinedInverseWeight d refinedP refinedR i m) J :=
    ((hcont i m).intervalIntegrable_of_Icc hab.le).1
  have hnn (i m : ℕ) (t : ℝ) (ht : t ∈ J) : 0 ≤ refinedInverseWeight d refinedP refinedR i m t :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hPos t (Ioc_subset_Icc_self ht) i).le
      (hPos t (Ioc_subset_Icc_self ht) m).le) _) (Real.rpow_nonneg (hPos t (Ioc_subset_Icc_self ht) i).le _)
  have hF₀ (i m) : 0 ≤ F i m := setIntegral_nonneg measurableSet_Ioc (hnn i m)
  have hFd (i : ℕ) : F i i = ∫ t in J, (d i t)^refinedR := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [refinedInverseWeight,div_self (hPos t (Ioc_subset_Icc_self ht) i).ne']
  let R (t : ℝ) := (smoothQ d 0 1 t)^refinedP
  have hRc : ContinuousOn R (Set.Icc a b) := ((hd 0).div (hd 1) (fun t ht => (hPos t ht 1).ne')).rpow_const
    (fun _ _ => Or.inr (zero_le_one.trans hp))
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hRc
  have hRx : 0 ≤ R x := Real.rpow_nonneg (div_nonneg (hPos x hx 0).le (hPos x hx 1).le) _
  let C := 1+S+R x/refinedRho
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hS,div_nonneg hRx hρ.le]
  have hzero (i n : ℕ) (hi : i≤n) (hn : n≤1) : F i n ≤ C*refinedRho^(n-i)*F i i := by
    by_cases h : i=n
    · subst n
      simp only [Nat.sub_self,pow_zero,mul_one]
      exact le_mul_of_one_le_left (hF₀ i i) hC
    obtain rfl : i=0 := by omega
    obtain rfl : n=1 := by omega
    have hi : IntegrableOn (fun t => (d 0 t)^refinedR) J :=
      (((hd 0).rpow_const (fun _ _ => Or.inr hr)).intervalIntegrable_of_Icc hab.le).1
    have hF := setIntegral_mono_on (hInt 0 1) (hi.const_mul (R x)) measurableSet_Ioc (fun t ht => by
      exact mul_le_mul_of_nonneg_right (hmax (Ioc_subset_Icc_self ht))
        (Real.rpow_nonneg (hPos _ (Ioc_subset_Icc_self ht) 0).le _))
    rw [integral_const_mul,← hFd] at hF
    have hle : R x ≤ C*refinedRho := by
      have ht : R x/refinedRho ≤ C := by dsimp [C]; linarith only [hS]
      exact (div_le_iff₀ hρ).mp ht
    exact hF.trans (by simp only [Nat.sub_zero,pow_one]; exact mul_le_mul_of_nonneg_right hle (hF₀ _ _))
  have hStep (i m n : ℕ) (him : i≤m) (_ : 0<m) (hmn : m≤n) (hn : n≤2*m) :
      F i n ≤ C*refinedRho^(n-m)*F i m := by
    have hle : S ≤ C := by dsimp [C]; linarith only [div_nonneg hRx hρ.le]
    exact (hs i m n him hmn hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (pow_nonneg hρ.le _)) (hF₀ i m))
  obtain ⟨D,hGrowth⟩ := refined_depth_growth F hC hρ.le (fun i => hF₀ i i) hzero hStep
  refine ⟨D,C^2*V,by positivity,fun i m him => ⟨hInt i m,?_⟩⟩
  change F i m ≤ _
  apply (hGrowth i m him).trans
  rw [hFd]
  exact (mul_le_mul_of_nonneg_left (hDiag i) (by positivity)).trans_eq (by unfold refinedInverseQuota; ring)

/-- Unweighted short inverse for the late numerator, in the same slope
measure and the same growth base as (7). -/
theorem refined_short_inverse_of_spatial {a b U : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Set.Icc a b))
    (hc : ∀ t ∈ Set.Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b) :
    ∃ C ≥ 0, ∀ i n : ℕ, i ≤ n → n ≤ 2*i →
      refinedTest (volume.restrict (Set.Ioc a b)) (fun t => (smoothQ d i n t)^refinedP) (C*refinedRho^(n-i)) := by
  have hp : 1 ≤ refinedP := by norm_num [refinedP]
  obtain ⟨K,hK,h⟩ := refined_short_smoothSlope ha hab hb (by norm_num : 0≤refinedRho) hp
    (r:=0) le_rfl hU hd hc hsp
  refine ⟨K*(volume.real (Set.Ioc a b)),by positivity,?_⟩
  intro i n hin hni
  have hi : ContinuousOn (fun t => (smoothQ d i n t)^refinedP) (Set.Icc a b) :=
    ((hd i).div (hd n) (fun t ht => (refined_inversePos ha hb hU hc t ht n).ne')).rpow_const
      (fun _ _ => Or.inr (zero_le_one.trans hp))
  refine ⟨(hi.intervalIntegrable_of_Icc hab.le).1,?_⟩
  have he (t : ℝ) (ht : t ∈ Set.Ioc a b) : refinedInverseWeight d refinedP 0 i i t = 1 := by
    simp [refinedInverseWeight, div_self (refined_inversePos ha hb hU hc t (Ioc_subset_Icc_self ht) i).ne']
  have hh := h i i n le_rfl hin hni
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,smul_eq_mul,mul_one] at hh
  simpa only [refinedInverseWeight,smoothQ,Real.rpow_zero,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hh

end Favard
#print axioms Favard.refinedSpatialInverseInput_of_frozen
#print axioms Favard.refined_long_inverse_of_spatial
#print axioms Favard.refined_short_inverse_of_spatial
