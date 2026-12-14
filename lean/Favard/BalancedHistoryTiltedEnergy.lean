import Favard.BalancedHistoryTiltedBand
import Favard.BalancedHistoryTiltedBandSum
import Favard.BalancedHistoryTiltedCone
import Favard.BalancedHistoryTiltedSobolev

/-! Angularly averaged spatial Fourier energies of balanced endpoint increments. -/
noncomputable section
open MeasureTheory Set Finset Filter
namespace Favard.TiltedPositiveAngular

open CorrelatedPlanar BalancedSchedule

set_option maxHeartbeats 1200000

def endpointCollision (h : ℤ) : ℝ := ∑ d : Digit, (tiltMass h d.1 d.2)^2

theorem endpointCollision_lower (h : ℤ) : (1/9:ℝ) ≤ endpointCollision h := by
  have hs := (endpointLaw_probability h).2 0
  have hC := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Digit)) (f := endpointLaw h 0)
  rw [hs] at hC
  change (1:ℝ)^2 ≤ ((univ : Finset Digit).card:ℝ)*endpointCollision h at hC
  have hCard : (univ : Finset Digit).card = 9 := by decide
  rw [hCard] at hC
  norm_num at hC
  linarith only [hC]

private theorem endpointFrequencyEnergy_nonneg (e : Bool) (h : ℤ) (n : ℕ) (U s : ℝ) :
    0 ≤ endpointFrequencyEnergy e h n U s := by cases e <;> exact sq_nonneg _

private theorem endpointFrequencyEnergy_integrable (e : Bool) (h : ℤ) (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : b < 3) :
    Integrable (Function.uncurry (endpointFrequencyEnergy e h n))
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  apply (integrable_prod_iff (endpointFrequencyEnergy_continuous e h n).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with U hU
    exact fourier_endpointIncrement_integrable e h n ⟨ha.trans hU.1,hU.2.trans_lt hb⟩
  · have hI : IntegrableOn (fun U => ∫ x, endpointSpaceEnergy e h n x U) (Set.Icc a b) :=
      (integrable_endpointSpaceEnergy e h n ha hb).integral_prod_right
    refine (hI.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with U hU
    have hp : U ∈ Set.Ioo (0:ℝ) 3 := ⟨ha.trans hU.1,hU.2.trans_lt hb⟩
    change (∫ x, endpointSpaceEnergy e h n x U) = ∫ s, ‖endpointFrequencyEnergy e h n U s‖
    simp only [Real.norm_eq_abs,abs_of_nonneg (endpointFrequencyEnergy_nonneg e h n U _)]
    cases e
    · exact endpointIncrement_plancherel h n (Ioo_subset_Icc_self hp)
    · exact endpointIncrement_deriv_plancherel h n hp

private theorem integral_rays_mono {F G : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hG : Continuous G.uncurry) {a b u v : ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (h : ∀ U ∈ Set.Icc a b, ∀ s ∈ Set.Icc u v, F U s ≤ G U s) :
    (∫ U in a..b, ∫ s in u..v, F U s) ≤ ∫ U in a..b, ∫ s in u..v, G U s := by
  apply intervalIntegral.integral_mono_on hab
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF u v).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG u v).intervalIntegrable _ _)
  intro U hU
  apply intervalIntegral.integral_mono_on huv
    ((hF.comp ((continuous_const (y:=U)).prodMk continuous_id) : Continuous (F U)).intervalIntegrable _ _)
    ((hG.comp ((continuous_const (y:=U)).prodMk continuous_id) : Continuous (G U)).intervalIntegrable _ _)
    (h U hU)

private theorem fourPow_ratio {m n : ℕ} (h : m ≤ n) :
    (4:ℝ)^m/(4:ℝ)^n = (1/4:ℝ)^(n-m) := by
  rw [show (4:ℝ)^n = (4:ℝ)^m*(4:ℝ)^(n-m) by
      rw [← pow_add,Nat.add_sub_of_le h],
    div_mul_eq_div_div,div_self (by positivity)]
  simp

private theorem frequencyWeight_band (n q : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc ((4:ℝ)^q) ((4:ℝ)^(q+1))) :
    endpointFrequencyWeight n s ^2 ≤ 16*endpointBandWeight n q := by
  let T := (4:ℝ)^n
  let R := (4:ℝ)^q
  have hT : 0 < T := by dsimp [T]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hs₀ : 0 < s := hR.trans_le hs.1
  have hs₁ : s ≤ 4*R := by simpa only [pow_succ'] using hs.2
  unfold endpointFrequencyWeight endpointBandWeight
  rw [abs_of_pos hs₀]
  by_cases hq : q ≤ n
  · rw [ite_eq_left hq]
    have hsq : (R/T)^2 = (1/16:ℝ)^(n-q) := by
      dsimp only [R,T]
      rw [fourPow_ratio hq,← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    have hg : (4*R/T)^2 = 16*(1/16:ℝ)^(n-q) := by rw [mul_div_assoc,mul_pow,hsq]; norm_num
    rw [← hg]
    apply pow_le_pow_left₀ (by split <;> positivity)
    split
    · exact div_le_div_of_nonneg_right hs₁ hT.le
    · rename_i hn
      have hsa : T < s := lt_of_not_ge hn
      exact (pow_le_one₀ (by positivity) ((div_le_one hs₀).mpr hsa.le)).trans
        ((le_div_iff₀ hT).mpr (by simpa using hsa.le.trans hs₁))
  · have hqn : n < q := Nat.lt_of_not_ge hq
    have hTR : T < R := by exact pow_lt_pow_right₀ (by norm_num) hqn
    rw [ite_eq_right hq, ite_eq_right (not_le.mpr (hTR.trans_le hs.1))]
    have hh : ((T/R)^2)^2 = (1/256:ℝ)^(q-n) := by
      dsimp only [R,T]
      rw [fourPow_ratio hqn.le,← pow_mul,← pow_mul, Nat.mul_comm (q-n),pow_mul]
      norm_num
    refine (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hT.le hR hs.1) 2) 2).trans ?_
    rw [hh]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem ray_energy_continuous (h : ℤ) (n : ℕ) :
    Continuous (Function.uncurry (fun U s => jetEnergy (endpointLaw h) n (rayX s U) (rayY s U))) :=
  show Continuous ((jetEnergy (endpointLaw h) n).uncurry ∘
      (fun p : ℝ × ℝ => (rayX p.2 p.1,rayY p.2 p.1))) from
    (jetEnergy_continuous _ _).comp (show Continuous (fun p : ℝ × ℝ => (rayX p.2 p.1,rayY p.2 p.1)) by
      unfold rayX rayY; fun_prop)

def endpointEnergyConstant : ℝ :=
  1200*multiplierConstant^2*endpointJetConstant +
  36*multiplierConstant^2*(2+4*(2*Real.pi)^2)

theorem endpointEnergyConstant_pos : 0 < endpointEnergyConstant := by
  unfold endpointEnergyConstant
  have hm := multiplierConstant_pos
  have hj := endpointJetConstant_pos
  positivity

private theorem endpoint_frequency_low (e : Bool) (h : ℤ) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    (∫ U in a..b, ∫ s in (0:ℝ)..1, endpointFrequencyEnergy e h n U s) ≤
      endpointEnergyConstant*(1/16:ℝ)^n := by
  let T : ℝ := 4^n
  let K : ℝ := 2+4*(2*Real.pi)^2
  let M : ℝ := 12*multiplierConstant^2*(1/T)^2*K
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := by dsimp [T]; exact one_le_pow₀ (by norm_num)
  have hM : 0 ≤ M := by have := multiplierConstant_pos; dsimp [M,K]; positivity
  have hPt (U : ℝ) (hU : U ∈ Set.Icc a b) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      endpointFrequencyEnergy e h n U s ≤ M := by
    have hS : |s| ≤ T := by rw [abs_of_nonneg hs.1]; exact hs.2.trans hT₁
    have hg : jetEnergy (endpointLaw h) n (rayX s U) (rayY s U) ≤ K := by
      have hh := jetEnergy_truncate (endpointLaw_probability h) (Nat.zero_le n) (rayX s U) (rayY s U)
      have he : jetEnergy (endpointLaw h) 0 (rayX s U) (rayY s U) = 1 := by
        have hcard : Fintype.card (DiffWord 0) = 1 := rfl
        norm_num [hcard,jetEnergy, transform, gradient, Fourier, CorrelatedPlanar.wordWeight,CorrelatedPlanar.center,
          diffPrefixCenter,diffPrefixCode,fourierAtom,phaseRate]
      rw [he,mul_one] at hh
      exact hh
    refine (endpointFrequencyEnergy_pointwise e h n ⟨ha.trans hU.1,hU.2.trans hb⟩).trans ?_
    have hW : endpointFrequencyWeight n s ^2 ≤ (1/T)^2 := by
      rw [endpointFrequencyWeight,ite_eq_left hS]
      apply pow_le_pow_left₀ (by positivity)
      rw [abs_of_nonneg hs.1]
      exact div_le_div_of_nonneg_right hs.2 hT.le
    have hR : (if e then (1+|s|)^2 else 1) ≤ (4:ℝ) := by
      cases e
      · norm_num
      · change (1+|s|)^2 ≤ (4:ℝ)
        rw [abs_of_nonneg hs.1,show (4:ℝ) = 2^2 by norm_num]
        exact pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) 2
    calc
      _ ≤ 3*multiplierConstant^2*4*(1/T)^2*K := by
        apply mul_le_mul _ hg (jetEnergy_nonneg _ _ _ _) (by positivity)
        apply mul_le_mul _ hW (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hR (by positivity)
      _ = M := by dsimp [M]; ring
  have h := integral_rays_mono (endpointFrequencyEnergy_continuous e h n)
    (G:=fun _ _ => M) continuous_const hab (by norm_num : (0:ℝ) ≤ 1) hPt
  have hPow : (1/T)^2 = (1/16:ℝ)^n := by
    have hh := fourPow_ratio (m:=0) (Nat.zero_le n)
    simp only [pow_zero,Nat.sub_zero] at hh
    dsimp only [T]
    rw [hh,← pow_mul,Nat.mul_comm n 2,pow_mul]
    norm_num
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,one_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (show b-a ≤ 3 by linarith) hM).trans ?_)
  rw [show 3*M = (36*multiplierConstant^2*K)*(1/16:ℝ)^n by dsimp [M]; rw [← hPow]; ring]
  unfold endpointEnergyConstant
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by have := endpointJetConstant_pos; positivity)) (by positivity)

private theorem endpoint_frequency_band (e : Bool) (h : ℤ) (n q : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    (∫ U in a..b, ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), endpointFrequencyEnergy e h n U s) ≤
      endpointEnergyConstant*endpointBandDecay (endpointCollision h) e n q := by
  let R : ℝ := 4^q
  let K : ℝ := 1200*multiplierConstant^2
  let E : ℝ := if e then R^2 else 1
  let W : ℝ := endpointBandWeight n q
  let G (U s : ℝ) := jetEnergy (endpointLaw h) n (rayX s U) (rayY s U)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; split <;> positivity
  have hW : 0 ≤ W := by unfold W endpointBandWeight; split <;> positivity
  have hPt (U : ℝ) (hU : U ∈ Set.Icc a b) (s : ℝ) (hs : s ∈ Set.Icc R ((4:ℝ)^(q+1))) :
      endpointFrequencyEnergy e h n U s ≤ (K*E*W)*G U s := by
    have hS : 0 ≤ s := hR.le.trans hs.1
    have hS₁ : s ≤ 4*R := by simpa only [pow_succ'] using hs.2
    have hW' := frequencyWeight_band n q hs
    have hE' : (if e then (1+|s|)^2 else 1) ≤ 25*E := by
      cases e
      · norm_num [E]
      · change (1+|s|)^2 ≤ 25*R^2
        rw [abs_of_nonneg hS,← show (5*R)^2 = 25*R^2 by ring]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    refine (endpointFrequencyEnergy_pointwise e h n ⟨ha.trans hU.1,hU.2.trans hb⟩).trans ?_
    change 3*multiplierConstant^2*(if e then (1+|s|)^2 else 1)*endpointFrequencyWeight n s ^2 *
      G U s ≤ _
    calc
      _ ≤ 3*multiplierConstant^2*(25*E)*(16*W)*G U s := by
        have hG := jetEnergy_nonneg (endpointLaw h) n (rayX s U) (rayY s U)
        apply mul_le_mul_of_nonneg_right _ hG
        apply mul_le_mul _ hW' (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hE' (by positivity)
      _ = _ := by dsimp [K]; ring
  have hI := integral_rays_mono (endpointFrequencyEnergy_continuous e h n)
    (G:=fun U s => (K*E*W)*G U s) (continuous_const.mul (ray_energy_continuous h n)) hab
    (by rw [pow_succ']; linarith : R ≤ (4:ℝ)^(q+1)) hPt
  simp_rw [intervalIntegral.integral_const_mul] at hI
  have hq : (4:ℝ)^(min q n) ≤ R := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
  rw [pow_succ' (4:ℝ) q] at hI ⊢
  refine hI.trans ((mul_le_mul_of_nonneg_left (endpoint_jet_cone (endpointLaw_probability h)
    (min_le_right q n) ha hab hb hR hq) (by positivity)).trans ?_)
  have hScale : E*R = relativeBandBase e ^ q := by
    cases e
    · simp [E,relativeBandBase,R]
    · change ((4:ℝ)^q)^2*(4:ℝ)^q = (64:ℝ)^q
      rw [← pow_succ ((4:ℝ)^q) 2,← pow_mul,Nat.mul_comm q 3,pow_mul]
      norm_num
  have hCol : collision (endpointLaw h) (min q n) = endpointCollision h ^ min q n :=
    endpointLaw_collision h (min q n)
  rw [hCol,
    show K*E*W*(endpointJetConstant*R*endpointCollision h ^ min q n) =
      K*endpointJetConstant*(E*R*endpointCollision h ^ min q n*W) by ring,
    hScale]
  apply mul_le_mul_of_nonneg_right ?_ (by
    have : 0 ≤ endpointCollision h := (by norm_num : (0:ℝ) ≤ 1/9).trans (endpointCollision_lower h)
    unfold W
    have : 0 ≤ relativeBandBase e := by cases e <;> norm_num [relativeBandBase]
    positivity)
  unfold K endpointEnergyConstant
  have := multiplierConstant_pos
  exact le_add_of_nonneg_right (by positivity)

/-- The actual tilted frozen suffix and its U-derivative have collision decay
after joint integration in angular and frequency coordinates. -/
theorem endpoint_frequency_energy_bound (e : Bool) (h : ℤ) (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 3) :
    (∫ U in Set.Icc a b, ∫ s, endpointFrequencyEnergy e h n U s) ≤
      10*endpointEnergyConstant*endpointBandRate (endpointCollision h) e ^ n := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact integral_integral_endpointBandDecay_bound (endpointCollision_lower h) hab
    endpointEnergyConstant_pos.le e n (endpointFrequencyEnergy_integrable e h n ha hb)
    (fun U hU => fourier_endpointIncrement_even e h n ⟨ha.trans hU.1,hU.2.trans_lt hb⟩)
    (endpoint_frequency_low e h n ha.le hab hb.le)
    (fun q => endpoint_frequency_band e h n q ha.le hab hb.le)

theorem endpoint_anchored_square {a b C : ℝ} (hab : a < b)
    (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C) (P₀ P : List ℤ) (h : ℤ) (n : ℕ)
    (hn : n ≤ P.length) (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P₀ U)
    (hMass : ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      d-c ≤ 3/(128*(4:ℝ)^P.length) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) P ≤ C*historyDU P₀ U)
    (hInt : IntegrableOn (fun U => historyAnchoredIncrementU P₀ P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyAnchoredIncrementU P₀ P h n U ^ 2) ≤
      (40*(C/4)^2*(128/3+1/(b-a))*endpointEnergyConstant)*
        Real.exp (-2*tiltDecay h*n) := by
  let r := endpointCollision h
  let δ := ((4:ℝ)^P.length)⁻¹
  let K := 2*(C/4)^2*(128/3+1/(b-a))
  let B := 10*endpointEnergyConstant
  have hC₀ : 0 ≤ K := by dsimp [K]; positivity
  have hC₁ : 0 ≤ B := by have := endpointEnergyConstant_pos; dsimp [B]; positivity
  have hr : 0 < r := (by norm_num : (0:ℝ) < 1/9).trans_le (endpointCollision_lower h)
  have ha : 0 < a := by
    have hh := (hstrip (show a ∈ Set.Icc a b from ⟨le_rfl,hab.le⟩)).1
    linarith
  have hb : b < 3 := by
    have hh := (hstrip (show b ∈ Set.Icc a b from ⟨hab.le,le_rfl⟩)).2
    linarith
  have h₀ := endpoint_frequency_energy_bound false h n ha hab.le hb
  have h₁ := endpoint_frequency_energy_bound true h n ha hab.le hb
  have hmain := historyAnchoredIncrementU_zone_fourier P₀ P h n hab ha hb hstrip hC hD hMass hInt
  have hscale : δ^2*(16:ℝ)^n ≤ 1 := by
    have he : (16:ℝ)^(P.length) > 0 := by positivity
    have h16 : ((4:ℝ)^P.length)^2 = (16:ℝ)^P.length := by
      rw [← pow_mul,Nat.mul_comm P.length 2,pow_mul]
      norm_num
    have heq : δ^2 = ((16:ℝ)^P.length)⁻¹ := by
      change (((4:ℝ)^P.length)⁻¹)^2 = _
      rw [inv_pow,h16]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hn)
      (by positivity)).trans_eq (inv_mul_cancel₀ he.ne')
  have hRate : (64*r)^n = (16:ℝ)^n*(4*r)^n := by rw [← mul_pow]; ring
  have hExp : Real.exp (-2*tiltDecay h*n) = (4*r)^n := by
    unfold tiltDecay
    rw [show (∑ i : Fin 3, ∑ j : Fin 3, (tiltMass h i j)^2) = r by
      change _ = endpointCollision h
      rw [endpointCollision,Fintype.sum_prod_type]]
    rw [show -2*(-Real.log (4*r)/2)*(n:ℝ) = (n:ℝ)*Real.log (4*r) by ring,
      Real.exp_nat_mul,Real.exp_log (by positivity)]
  have h₀' : (∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2) ≤ B*(4*r)^n := h₀
  have h₁' : (∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2) ≤ B*(64*r)^n := h₁
  refine hmain.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₀' (mul_le_mul_of_nonneg_left h₁' (sq_nonneg δ))) hC₀).trans ?_)
  change K*(B*(4*r)^n+δ^2*(B*(64*r)^n)) ≤ _
  rw [hRate,hExp]
  calc
    _ = K*(B*(4*r)^n+ (δ^2*(16:ℝ)^n)*(B*(4*r)^n)) := by ring
    _ ≤ K*(B*(4*r)^n+1*(B*(4*r)^n)) := by
      have hnonneg : 0 ≤ B*(4*r)^n := mul_nonneg hC₁ (pow_nonneg (mul_nonneg (by norm_num) hr.le) n)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hscale hnonneg)) hC₀
    _ = _ := by dsimp [K,B]; ring

theorem endpoint_short_square {a b C : ℝ} (hab : a < b)
    (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C) (P : List ℤ) (h : ℤ) (n : ℕ)
    (hn : n ≤ P.length) (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P U)
    (hMass : ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      d-c ≤ 3/(128*(4:ℝ)^P.length) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) P ≤ C*historyDU P U)
    (hInt : IntegrableOn (fun U => historyIncrementU P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyIncrementU P h n U ^ 2) ≤
      (40*(C/4)^2*(128/3+1/(b-a))*endpointEnergyConstant)*
        Real.exp (-2*tiltDecay h*n) := by
  simpa only [historyAnchoredIncrementU_self] using
    endpoint_anchored_square hab hstrip hC P P h n hn hD hMass
      (by simpa only [historyAnchoredIncrementU_self] using hInt)

end Favard.TiltedPositiveAngular
