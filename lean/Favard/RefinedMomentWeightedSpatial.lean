import Favard.RefinedMomentRateGrowth
import Favard.RefinedMomentKernelBudget

/-! The localized angular reproducing envelope retains the local rate under Hölder. -/
noncomputable section
open MeasureTheory Set
namespace Favard

private theorem decay_weighted_holder {W R : ℝ → ℝ}
    (hW : Integrable W) (hWR : Integrable (fun x => W x*R x))
    (hW₀ : ∀ x, 0 ≤ W x) (hR₀ : ∀ x, 0 ≤ R x) :
    Integrable (fun x => W x*(R x)^(2/3:ℝ)) ∧
      (∫ x, W x*(R x)^(2/3:ℝ)) ≤
        (∫ x, W x)^(1/3:ℝ)*(∫ x, W x*R x)^(2/3:ℝ) := by
  let f : ℝ → ℝ := fun x => (W x)^(1/3:ℝ)
  let g : ℝ → ℝ := fun x => (W x*R x)^(2/3:ℝ)
  have hf₀ (x) : 0 ≤ f x := Real.rpow_nonneg (hW₀ x) _
  have hg₀ (x) : 0 ≤ g x := Real.rpow_nonneg (mul_nonneg (hW₀ x) (hR₀ x)) _
  have hf₁ (x) : f x^(3:ℝ) = W x := by
    dsimp [f]
    rw [← Real.rpow_mul (hW₀ x)]
    norm_num
  have hg₁ (x) : g x^(3/2:ℝ) = W x*R x := by
    dsimp [g]
    rw [← Real.rpow_mul (mul_nonneg (hW₀ x) (hR₀ x))]
    norm_num
  have hf : MemLp f (ENNReal.ofReal 3) volume := by
    apply (integrable_norm_rpow_iff (p := ENNReal.ofReal 3) _ (by simp) (by simp)).mp
    · simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3),Real.norm_of_nonneg (hf₀ _),hf₁] using hW
    · exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).measurable.comp_aemeasurable
        hW.aemeasurable).aestronglyMeasurable
  have hg : MemLp g (ENNReal.ofReal (3/2)) volume := by
    apply (integrable_norm_rpow_iff (p := ENNReal.ofReal (3/2)) _ (by norm_num) (by simp)).mp
    · simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2),Real.norm_of_nonneg (hg₀ _),hg₁] using hWR
    · exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).measurable.comp_aemeasurable
        hWR.aemeasurable).aestronglyMeasurable
  have hprod (x : ℝ) : f x*g x = W x*(R x)^(2/3:ℝ) := by
    dsimp [f,g]
    rw [Real.mul_rpow (hW₀ x) (hR₀ x),← mul_assoc,← Real.rpow_add' (hW₀ x) (by norm_num)]
    norm_num
  have hpair : Real.HolderConjugate 3 (3/2) := Real.holderConjugate_iff.mpr (by norm_num)
  constructor
  · letI : (ENNReal.ofReal 3).HolderTriple (ENNReal.ofReal (3/2)) 1 := hpair.ennrealOfReal
    exact (hf.integrable_mul hg).congr (Filter.Eventually.of_forall hprod)
  · have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpair (Filter.Eventually.of_forall hf₀)
      (Filter.Eventually.of_forall hg₀) hf hg
    simpa only [hprod,hf₁,hg₁,show (1:ℝ)/(3/2)=2/3 by norm_num] using h

/-- The actual spectral-moment input restricted to the enlarged window. -/
def refinedSpectralAngularInput (a : ℝ) (b : ℕ) : ℝ → ℝ :=
  (Ioc a (1/2)).indicator (fun z => refinedChosenSpectralMoment b (5/2) (refinedSlope z))

theorem refinedSpectralAngularInput_nonneg (a : ℝ) (b : ℕ) (z : ℝ) :
    0 ≤ refinedSpectralAngularInput a b z := by
  unfold refinedSpectralAngularInput
  by_cases hz : z ∈ Ioc a (1/2)
  · rw [Set.indicator_of_mem hz]
    exact refinedChosenSpectralMoment_nonneg _ _ _
  · rw [Set.indicator_of_notMem hz]

theorem refinedSpectralAngularInput_integrable (a : ℝ) (b : ℕ) :
    Integrable (refinedSpectralAngularInput a b) :=
  (refinedChosenSpectralMoment_integrableOn b (show (0:ℝ) ≤ 5/2 by norm_num) a (1/2)).integrable_indicator
    measurableSet_Ioc

/-- The frequency moment transported to the center of an angular bin. -/
def refinedSpectralAngularBudget (a : ℝ) (b : ℕ) (z : ℝ) : ℝ :=
  ∫ w, refinedAngularDecay b 4 (w-z)*refinedSpectralAngularInput a b w

theorem refinedSpectralAngularBudget_nonneg (a : ℝ) (b : ℕ) (z : ℝ) :
    0 ≤ refinedSpectralAngularBudget a b z :=
  integral_nonneg fun _ => mul_nonneg (refinedAngularDecay_nonneg _ _ _) (refinedSpectralAngularInput_nonneg _ _ _)

theorem refinedSpectralAngularBudget_total {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ,
      refinedTest volume (refinedSpectralAngularBudget a b) (C*refinedTau^b) := by
  let N := ∫ z, refinedAngularDecay 0 4 z
  let K := 2*Real.pi^2*(∫ y, y^2*refinedChosenProfile y)
  have hN : 0 ≤ N := integral_nonneg (refinedAngularDecay_nonneg _ _)
  refine ⟨N*(32000*K^2),by positivity,?_⟩
  intro b
  obtain ⟨hI,hEq⟩ := refinedAngularDecay_convolve b (by norm_num : 1 < 4)
    (refinedSpectralAngularInput_integrable a b) (refinedSpectralAngularInput_nonneg a b)
  refine ⟨hI,?_⟩
  change (∫ w, refinedSpectralAngularBudget a b w) ≤ _
  rw [show (∫ w, refinedSpectralAngularBudget a b w) =
    N*(∫ w, refinedSpectralAngularInput a b w) from hEq,
    refinedSpectralAngularInput,integral_indicator measurableSet_Ioc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (refinedChosenSpectralMoment_five_halves b ha ha' le_rfl) hN

set_option maxHeartbeats 1000000 in
/-- The angular envelope has an integrated bound incorporating both the local
original rate and the weighted spectral moment. -/
theorem refinedChosenSpatial_weighted {a' a c : ℝ} (ha' : 1/3 < a') (haa' : a' < a)
    (hac : a ≤ c) (hc : c < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b m : ℕ), b ≤ m → m ≤ b+2 → ∀ {z₀ : ℝ}, z₀ ∈ Icc a c →
      ∃ G : ℝ → ℝ, Integrable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ z, |(4:ℝ)^b*(z-z₀)| ≤ 1 → ∀ x, (refinedAngularIncrement refinedChosenTest b z x)^2 ≤ G x) ∧
        (∫ x, G x) ≤ C*((triangleKernel m z₀)^(1/3:ℝ)*(refinedSpectralAngularBudget a' b z₀)^(2/3:ℝ) +
          (1/256:ℝ)^m) := by
  have ha'' : a' ≤ 1/2 := by linarith
  obtain ⟨A,hA,hRate⟩ := refinedTriangle_offCenter ha' ha''
  obtain ⟨B,hB,hLinear⟩ := refinedChosenLinearSpectrum ha' ha''
  let L := ‖refinedChosenTest‖*(10*∫ x, ‖refinedChosenTest x‖)
  let P₀ := refinedReproducerWeight (1/8) (by norm_num) 0 12 0 0
  let δ := min (a-a') (1/2-c)
  let N₁ := ∫ z, refinedAngularDecay 0 4 z
  let N₂ := ∫ z, refinedAngularDecay 0 2 z
  let N₃ := P₀*(∫ z, refinedAngularDecay 0 12 z)
  let V₁ := P₀*(B*A)^(1/3:ℝ)
  let V₂ := P₀*(L/δ^10)*(256:ℝ)^2
  let C := max 1 (N₃*(V₁*N₁^(1/3:ℝ)+V₂*N₂))
  have hL : 0 ≤ L :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))
  have hP₀ : 0 ≤ P₀ := refinedReproducerWeight_nonneg _ _ _ _ _ _
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hN₁ : 0 ≤ N₁ := integral_nonneg (refinedAngularDecay_nonneg _ _)
  have hN₂ : 0 ≤ N₂ := integral_nonneg (refinedAngularDecay_nonneg _ _)
  have hN₃ : 0 ≤ N₃ := mul_nonneg hP₀ (integral_nonneg (refinedAngularDecay_nonneg _ _))
  have hV₁ : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hV₂ : 0 ≤ V₂ := by dsimp [V₂]; positivity
  refine ⟨C,le_max_left _ _,?_⟩
  intro b m hbm hmb z₀ hz₀
  let S := (4:ℝ)^b
  let H := refinedAngularIncrement refinedChosenTest b
  let U := fun w => ∫ x, (H w x)^2
  let P := refinedReproducerWeight (1/8) (by norm_num) b 12 z₀
  let W := fun w => refinedAngularDecay b 4 (w-z₀)
  let Z := fun w => refinedAngularDecay b 2 (w-z₀)
  let Q := refinedSpectralAngularInput a' b
  let D := triangleKernel m z₀
  have hS : 0 < S := by dsimp [S]; positivity
  have hz : z₀ ∈ Icc a' (1/2) := ⟨haa'.le.trans hz₀.1,hz₀.2.trans hc.le⟩
  have hD : 0 ≤ D := (show 0 ≤ (3*a'-1)/2*(1/3:ℝ)^m from
    mul_nonneg (by linarith) (by positivity)).trans (refinedTriangle_floor m ha' hz.1 hz.2)
  have hW : Integrable W := (refinedAngularDecay_integrable b (by norm_num : 1 < 4)).comp_sub_right z₀
  have hZ : Integrable Z := (refinedAngularDecay_integrable b (by norm_num : 1 < 2)).comp_sub_right z₀
  have hW₀ (w : ℝ) : 0 ≤ W w := refinedAngularDecay_nonneg _ _ _
  have hZ₀ (w : ℝ) : 0 ≤ Z w := refinedAngularDecay_nonneg _ _ _
  have hWQ : Integrable (fun w => W w*Q w) := by
    refine ((refinedSpectralAngularInput_integrable a' b).const_mul S).mono'
      (hW.aestronglyMeasurable.mul (refinedSpectralAngularInput_integrable a' b).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW₀ _) (refinedSpectralAngularInput_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_right (refinedAngularDecay_le _ _ _) (refinedSpectralAngularInput_nonneg _ _ _)
  obtain ⟨hWH,hHolder⟩ := decay_weighted_holder hW hWQ hW₀ (refinedSpectralAngularInput_nonneg a' b)
  have hP (w : ℝ) : P w = P₀*refinedAngularDecay b 12 (w-z₀) :=
    refinedReproducerWeight_normalize _ _ _ _ _ _
  have hMass : (∫ w, P w) = N₃ := by
    simp_rw [hP,integral_const_mul,refinedAngularDecay_mass b 12 z₀]
    rfl
  have hRaw (w : ℝ) : 0 ≤ U w ∧ U w ≤ L*S := by
    refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
    exact (refinedAngularIncrement_L2 refinedChosenTest refinedChosenProfile.integrable b w).2.trans_eq
      (by dsimp [L,S]; rw [pow_succ]; ring)
  have hU : AEStronglyMeasurable U volume := by
    have hJoint : Continuous (fun p : ℝ × ℝ => (H p.1 p.2)^2) :=
      ((refinedAngularProfile_joint_continuous refinedChosenTest (b+1)).sub
        (refinedAngularProfile_joint_continuous refinedChosenTest b)).pow 2
    exact hJoint.measurable.aestronglyMeasurable.integral_prod_right'
  have hPprod : Integrable (fun w => P w*U w) := by
    have hPi := refinedReproducerWeight_integrable (1/8) (by norm_num) b (by norm_num : 1 < 12) z₀
    refine (hPi.const_mul (L*S)).mono' (hPi.aestronglyMeasurable.mul hU) ?_
    exact Filter.Eventually.of_forall fun w => by
      have hP₀' : 0 ≤ P w := refinedReproducerWeight_nonneg _ _ _ _ _ _
      rw [Real.norm_of_nonneg (mul_nonneg hP₀' (hRaw w).1),mul_comm (L*S)]
      exact mul_le_mul_of_nonneg_left (hRaw w).2 hP₀'
  have hBound (w : ℝ) :
      P w*U w ≤ (V₁*D^(1/3:ℝ))*(W w*(Q w)^(2/3:ℝ)) + (V₂*(1/256:ℝ)^m)*Z w := by
    have hQ₀ : 0 ≤ Q w := refinedSpectralAngularInput_nonneg _ _ _
    let x := 1+|S*(w-z₀)|
    have hx : 1 ≤ x := by dsimp [x]; linarith only [abs_nonneg (S*(w-z₀))]
    have hx₀ := zero_lt_one.trans_le hx
    by_cases hw : w ∈ Ioc a' (1/2)
    · have hw' : w ∈ Icc a' (1/2) := Ioc_subset_Icc_self hw
      have ht := (by norm_num : (0:ℝ) ≤ 1/2).trans (refinedSlope_band (ha'.le.trans hw'.1) hw'.2).1
      have hg := refinedChosenAngularIncrement_interpolate b ht
      have hEq : refinedSlope w/(1+refinedSlope w) = w := refinedSlope_inverse (by linarith [hw'.2])
      rw [hEq] at hg
      have hg' : U w ≤ (refinedChosenSpectralMoment b 1 (refinedSlope w))^(1/3:ℝ)*
          (refinedChosenSpectralMoment b (5/2) (refinedSlope w))^(2/3:ℝ) := by
        simpa only [refinedChosenSpectralMoment,Real.rpow_one] using hg
      have hQ : Q w = refinedChosenSpectralMoment b (5/2) (refinedSlope w) :=
        Set.indicator_of_mem hw _
      have hlin := (hLinear b hw').trans
        (mul_le_mul_of_nonneg_left (hRate b m hbm hmb hz hw') (by linarith : 0 ≤ B))
      have hlin' : refinedChosenSpectralMoment b 1 (refinedSlope w) ≤ (B*A)*x^3*D := by
        exact hlin.trans_eq (by dsimp only [x,S]; ring)
      have hlin'' := Real.rpow_le_rpow (refinedChosenSpectralMoment_nonneg b 1 (refinedSlope w)) hlin'
        (by norm_num : (0:ℝ) ≤ 1/3)
      have hxRoot : (x^3)^(1/3:ℝ) = x := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hx₀.le]
        norm_num
      rw [Real.mul_rpow (by positivity) hD,Real.mul_rpow (by positivity) (by positivity),
        hxRoot] at hlin''
      rw [← hQ] at hg'
      have hU' : U w ≤ ((B*A)^(1/3:ℝ)*x*D^(1/3:ℝ))*(Q w)^(2/3:ℝ) :=
        hg'.trans (mul_le_mul_of_nonneg_right hlin'' (Real.rpow_nonneg (refinedSpectralAngularInput_nonneg _ _ _) _))
      rw [hP]
      have hDec : refinedAngularDecay b 12 (w-z₀)*x ≤ W w := by
        change S/x^12*x ≤ S/x^4
        have hpow : x^5 ≤ x^12 := pow_le_pow_right₀ hx (by decide)
        rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_assoc,← pow_succ' x 4]
        exact mul_le_mul_of_nonneg_left hpow hS.le
      calc
        _ ≤ (P₀*refinedAngularDecay b 12 (w-z₀))*
            (((B*A)^(1/3:ℝ)*x*D^(1/3:ℝ))*(Q w)^(2/3:ℝ)) :=
          mul_le_mul_of_nonneg_left hU' (mul_nonneg hP₀ (refinedAngularDecay_nonneg _ _ _))
        _ = (V₁*D^(1/3:ℝ)*(Q w)^(2/3:ℝ))*(refinedAngularDecay b 12 (w-z₀)*x) := by
          dsimp only [V₁]; ring
        _ ≤ (V₁*D^(1/3:ℝ)*(Q w)^(2/3:ℝ))*W w :=
          mul_le_mul_of_nonneg_left hDec (by positivity)
        _ = (V₁*D^(1/3:ℝ))*(W w*(Q w)^(2/3:ℝ)) := by ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) (hZ₀ _))
    · have hfar : δ ≤ |w-z₀| := by
        by_cases hw₁ : w ≤ a'
        · exact (min_le_left _ _).trans (by linarith [hz₀.1,neg_le_abs (w-z₀)])
        · have hw₂ : 1/2 < w := lt_of_not_ge (fun h => hw ⟨lt_of_not_ge hw₁,h⟩)
          exact (min_le_right _ _).trans (by linarith [hz₀.2,le_abs_self (w-z₀)])
      have hxd : S*δ ≤ x := by
        dsimp only [x]
        rw [abs_mul,abs_of_pos hS]
        linarith only [mul_le_mul_of_nonneg_left hfar hS.le]
      have hDec : refinedAngularDecay b 12 (w-z₀) ≤ Z w*((S*δ)^10)⁻¹ := by
        change S/x^12 ≤ (S/x^2)*((S*δ)^10)⁻¹
        rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ hS.le
        rw [show (12:ℕ)=2+10 by decide,pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxd 10) (by positivity)
      have htail : (P₀*((S*δ)^10)⁻¹)*(L*S) ≤ V₂*(1/256:ℝ)^m := by
        have hb' : ((1/4:ℝ)^9)^b ≤ (1/256:ℝ)^b :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) b
        have hm' : (1/256:ℝ)^b ≤ (256:ℝ)^2*(1/256:ℝ)^m := by
          have h := pow_le_pow_of_le_one (show 0 ≤ (1/256:ℝ) by norm_num) (by norm_num) hmb
          rw [pow_add] at h
          have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (256:ℝ)^2 by positivity)
          simpa only [mul_assoc,show (1/256:ℝ)^2*(256:ℝ)^2=1 by norm_num,mul_one,
            mul_comm ((1/256:ℝ)^m) ((256:ℝ)^2)] using hh
        calc
          _ = P₀*(L/δ^10)*((1/4:ℝ)^9)^b := by
            have hInv : ((1/4:ℝ)^9)^b = (S^9)⁻¹ := by
              rw [pow_right_comm (1/4:ℝ) 9 b]
              dsimp only [S]
              rw [one_div,← inv_pow,← inv_pow]
            rw [hInv,mul_pow,show S^10=S^9*S by rw [pow_succ]]
            field_simp [hS.ne',hδ.ne']
            <;> ring
          _ ≤ P₀*(L/δ^10)*((256:ℝ)^2*(1/256:ℝ)^m) :=
            mul_le_mul_of_nonneg_left (hb'.trans hm') (by positivity)
          _ = _ := by dsimp [V₂]; ring
      rw [hP]
      calc
        _ ≤ (P₀*refinedAngularDecay b 12 (w-z₀))*(L*S) :=
          mul_le_mul_of_nonneg_left (hRaw w).2 (mul_nonneg hP₀ (refinedAngularDecay_nonneg _ _ _))
        _ ≤ (P₀*(Z w*((S*δ)^10)⁻¹))*(L*S) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDec hP₀) (by positivity)
        _ = ((P₀*((S*δ)^10)⁻¹)*(L*S))*Z w := by ring
        _ ≤ (V₂*(1/256:ℝ)^m)*Z w := mul_le_mul_of_nonneg_right htail (hZ₀ _)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity)
          (mul_nonneg (hW₀ _) (Real.rpow_nonneg (refinedSpectralAngularInput_nonneg _ _ _) _)))
  let G := fun x => (∫ w, P w)*∫ w, P w*(H w x)^2
  obtain ⟨hG,hG₀,hGenv,hGEq⟩ := refinedChosenAngularBin_majorant b 12 (by norm_num) z₀
  refine ⟨G,hG,hG₀,hGenv,?_⟩
  have hEq : (∫ x, G x) = N₃*∫ w, P w*U w := by
    change (∫ x, G x) = _
    exact hGEq.trans (by rw [hMass])
  have hH := integral_mono_ae hPprod
    ((hWH.const_mul (V₁*D^(1/3:ℝ))).add (hZ.const_mul (V₂*(1/256:ℝ)^m)))
    (Filter.Eventually.of_forall hBound)
  change (∫ w, P w*U w) ≤ ∫ w, (V₁*D^(1/3:ℝ))*(W w*(Q w)^(2/3:ℝ))+
    (V₂*(1/256:ℝ)^m)*Z w at hH
  have hZMass : (∫ w, Z w) = N₂ := refinedAngularDecay_mass b 2 z₀
  rw [integral_add (hWH.const_mul _) (hZ.const_mul _),integral_const_mul,integral_const_mul,
    hZMass] at hH
  rw [hEq]
  have hh : (∫ w, W w*(Q w)^(2/3:ℝ)) ≤
      N₁^(1/3:ℝ)*(refinedSpectralAngularBudget a' b z₀)^(2/3:ℝ) := by
    have hN : (∫ w, W w) = N₁ := refinedAngularDecay_mass b 4 z₀
    exact hHolder.trans_eq (by rw [hN]; rfl)
  have hB₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ V₁*D^(1/3:ℝ) by positivity)
  have hAdd := add_le_add hB₁ (le_refl ((V₂*(1/256:ℝ)^m)*N₂))
  have hFact (e : ℝ) (he : 0 ≤ e) : V₁*D^(1/3:ℝ)*(N₁^(1/3:ℝ)*e)+(V₂*(1/256:ℝ)^m)*N₂ ≤
      (V₁*N₁^(1/3:ℝ)+V₂*N₂)*(D^(1/3:ℝ)*e+(1/256:ℝ)^m) := by
    have hcross : 0 ≤ (V₁*N₁^(1/3:ℝ))*(1/256:ℝ)^m+(V₂*N₂)*(D^(1/3:ℝ)*e) := by
      positivity
    calc
      _ ≤ _ + ((V₁*N₁^(1/3:ℝ))*(1/256:ℝ)^m+(V₂*N₂)*(D^(1/3:ℝ)*e)) :=
        le_add_of_nonneg_right hcross
      _ = _ := by ring
  let e := (refinedSpectralAngularBudget a' b z₀)^(2/3:ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg (refinedSpectralAngularBudget_nonneg _ _ _) _
  have he' : 0 ≤ D^(1/3:ℝ)*e+(1/256:ℝ)^m := by positivity
  change _ ≤ C*(D^(1/3:ℝ)*e+(1/256:ℝ)^m)
  calc
    _ ≤ N₃*(V₁*D^(1/3:ℝ)*(N₁^(1/3:ℝ)*e)+(V₂*(1/256:ℝ)^m)*N₂) :=
      mul_le_mul_of_nonneg_left (hH.trans hAdd) hN₃
    _ ≤ N₃*((V₁*N₁^(1/3:ℝ)+V₂*N₂)*(D^(1/3:ℝ)*e+(1/256:ℝ)^m)) :=
      mul_le_mul_of_nonneg_left (hFact e he) hN₃
    _ = (N₃*(V₁*N₁^(1/3:ℝ)+V₂*N₂))*(D^(1/3:ℝ)*e+(1/256:ℝ)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) he'

end Favard
