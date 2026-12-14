import Favard.SignedSpectrumIntegral
import Favard.CubicCoefficients

/-! Changing only the common projection angle in a frozen triple. All
coefficient bounds are uniform in the signed coefficients and prefix depths. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

private theorem product_unit_change {a b c d : ℝ} (ha : 0 ≤ a) (h₁ : a ≤ 1) (hd : 0 ≤ d) (h₂ : d ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d=(a-c)*d+a*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h₂) (mul_le_of_le_one_left (abs_nonneg _) h₁)

theorem cubicCoord_lipschitz (b : ℕ) (x y : ℝ) : |cubicCoord b x-cubicCoord b y| ≤ Real.pi*|x-y| := by
  have h (j : ℕ) : |cubicCoord j x-cubicCoord j y| ≤ Real.pi*(1-kernelScale j)*|x-y| := by
    induction j with
    | zero => simp [cubicCoord,kernelScale]
    | succ j ih =>
      let D := (4:ℝ)^(j+1)
      let f (v : ℝ) := Real.cos (3*Real.pi*(v/D))
      have hcos := (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans (Real.abs_cos_sub_cos_le _ _)
      have he : |3*Real.pi*(x/D)-3*Real.pi*(y/D)| = 3*Real.pi*kernelScale (j+1)*|x-y| := by
        have hs : kernelScale (j+1) = D⁻¹ := by dsimp [kernelScale,D]; rw [div_pow]; simp
        rw [hs,show 3*Real.pi*(x/D)-3*Real.pi*(y/D) = (3*Real.pi*D⁻¹)*(x-y) by ring,
          abs_mul,abs_of_nonneg (show 0 ≤ 3*Real.pi*D⁻¹ by dsimp [D]; positivity)]
      rw [he] at hcos
      have hp := product_unit_change (b := |f x|) (c := cubicCoord j y) (cubicCoord_nonneg j x) (cubicCoord_truncate (Nat.zero_le j) x)
        (abs_nonneg (f y)) (Real.abs_cos_le_one _)
      change |cubicCoord j x*(abs (f x))-cubicCoord j y*(abs (f y))| ≤ _
      refine (hp.trans (add_le_add ih hcos)).trans_eq ?_
      rw [kernelScale_succ]
      ring
  have hscale : 1-kernelScale b ≤ 1 := sub_le_self _ (kernelScale_pos b).le
  exact (h b).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hscale) (abs_nonneg _))

theorem cubicProjection_angle_change (b : ℕ) (z w s : ℝ) :
    |cubicProjection b z s-cubicProjection b w s| ≤ 2*Real.pi*|z-w| *|s| := by
  have h := product_unit_change (b := cubicCoord b (z*s)) (c := cubicCoord b ((1-w)*s))
    (cubicCoord_nonneg b ((1-z)*s)) (cubicCoord_truncate (Nat.zero_le b) _)
    (cubicCoord_nonneg b (w*s)) (cubicCoord_truncate (Nat.zero_le b) _)
  refine (h.trans (add_le_add (cubicCoord_lipschitz _ _ _) (cubicCoord_lipschitz _ _ _))).trans_eq ?_
  rw [show (1-z)*s-(1-w)*s= -((z-w)*s) by ring,abs_neg,← sub_mul,abs_mul]
  ring

def frozenCubicModulus (i j k : ℕ) (a b c z s : ℝ) :=
  cubicProjection i z (a*s)*cubicProjection j z (b*s)*cubicProjection k z (c*s)

theorem frozenCubicModulus_angle_change (i j k : ℕ) {a b c : ℝ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (z w s : ℝ) :
    |frozenCubicModulus i j k a b c z s-frozenCubicModulus i j k a b c w s| ≤
      12*Real.pi*|z-w| *|s| := by
  let F (n : ℕ) (r v : ℝ) := cubicProjection n v (r*s)
  have hn (n : ℕ) (r v : ℝ) : 0 ≤ F n r v := cubicProjection_nonneg _ _ _
  have hu (n : ℕ) (r v : ℝ) : F n r v ≤ 1 := cubicProjection_le_one _ _ _
  have hL (n : ℕ) (r : ℝ) (hr : |r| ≤ 2) : |F n r z-F n r w| ≤ 4*Real.pi*|z-w| *|s| := by
    have h := cubicProjection_angle_change n z w (r*s)
    rw [abs_mul] at h
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg s))
      (show 0 ≤ 2*Real.pi*|z-w| by positivity)
    exact h.trans (hh.trans_eq (by ring))
  have h₂ := product_unit_change (a := F i a z) (b := F j b z) (c := F i a w) (d := F j b w)
    (hn _ _ _) (hu _ _ _) (hn _ _ _) (hu _ _ _)
  have h₃ := product_unit_change (a := F i a z*F j b z) (b := F k c z) (c := F i a w*F j b w) (d := F k c w)
    (mul_nonneg (hn _ _ _) (hn _ _ _)) ((mul_le_of_le_one_right (hn _ _ _) (hu _ _ _)).trans (hu _ _ _))
    (hn _ _ _) (hu _ _ _)
  change |F i a z*F j b z*F k c z-F i a w*F j b w*F k c w| ≤ _
  linarith only [h₃,h₂,hL i a ha,hL j b hb,hL k c hc]

def frozenCubicMass (i j k : ℕ) (a b c z R : ℝ) :=
  ∫ s in -R..R, cubicWeight s*frozenCubicModulus i j k a b c z s

def cubicAngularMass (m : ℕ) (z : ℝ) :=
  ∫ s in -cubicCutoff m..cubicCutoff m, weightedCube (cubicProjection m z) s

private theorem continuous_cubic_frozen (i j k : ℕ) (a b c z : ℝ) :
    Continuous (fun s => cubicWeight s*frozenCubicModulus i j k a b c z s) := by
  have h (n : ℕ) (r : ℝ) : Continuous (fun s => cubicProjection n z (r*s)) :=
    (cubicProjection_continuous n).comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  exact continuous_cubicWeight.mul (((h _ _).mul (h _ _)).mul (h _ _))

/-- The conditional mass at a discrete frozen angle is controlled by the
single cubic mass at any neighboring angle, plus its explicit coupling cost. -/
theorem frozenCubicMass_near (m i j k : ℕ) (h₁ : m ≤ i) (h₂ : m ≤ j) (h₃ : m ≤ k)
    {a b c R d z w : ℝ} (ha : |a| ∈ Icc (1/2:ℝ) 2) (hb : |b| ∈ Icc (1/2:ℝ) 2)
    (hc : |c| ∈ Icc (1/2:ℝ) 2) (hR : 1 ≤ R) (hcut : 2*R ≤ cubicCutoff m) (hzw : |z-w| ≤ d) :
    frozenCubicMass i j k a b c z R ≤ 4*cubicAngularMass m w+48*Real.pi*d*R^(2+1/16:ℝ) := by
  have hr : 0 < R := by linarith
  have hd := (abs_nonneg _).trans hzw
  let K := 24*Real.pi*d*(R^(1/16:ℝ))*R
  have h := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((continuous_cubic_frozen i j k a b c z).intervalIntegrable (μ := volume) _ _)
    (((continuous_cubic_frozen i j k a b c w).add continuous_const).intervalIntegrable (μ := volume) _ _) (fun s hs => by
      change cubicWeight s*frozenCubicModulus i j k a b c z s ≤ cubicWeight s*frozenCubicModulus i j k a b c w s+K
      have hs' := abs_le.mpr hs
      have hw : cubicWeight s ≤ 2*R^(1/16:ℝ) := by
        refine (Real.rpow_le_rpow (by positivity : 0 ≤ 1+|s|) (by linarith : 1+|s| ≤ 2*R) (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) hr.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
      have hdif := (le_abs_self _).trans (frozenCubicModulus_angle_change i j k ha.2 hb.2 hc.2 z w s)
      have hb' := mul_le_mul (mul_le_mul_of_nonneg_left hzw (show 0 ≤ 12*Real.pi by positivity)) hs' (abs_nonneg _) (by positivity)
      have hh := mul_le_mul_of_nonneg_left (hdif.trans hb') (show 0 ≤ cubicWeight s by unfold cubicWeight; positivity)
      have hhh := mul_le_mul_of_nonneg_right hw (show 0 ≤ 12*Real.pi*d*R by positivity)
      dsimp [K]
      linarith only [hh,hhh])
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add ((continuous_cubic_frozen i j k a b c w).intervalIntegrable (μ := volume) _ _)
    ((continuous_const (y:=K)).intervalIntegrable _ _),intervalIntegral.integral_const] at h
  have hcoef := cubicProjection_triple_coeff_le m i j k h₁ h₂ h₃ w ha hb hc hr.le hcut
  have he : (∫ s in -R..R, weightedCubicTriple (cubicProjection i w) (cubicProjection j w) (cubicProjection k w) a b c s) =
      frozenCubicMass i j k a b c w R := by
    unfold weightedCubicTriple frozenCubicMass frozenCubicModulus
    congr 1
    funext s
    ring
  rw [he] at hcoef
  change frozenCubicMass i j k a b c z R ≤ frozenCubicMass i j k a b c w R + (R- -R) • K at h
  change _ ≤ 4*cubicAngularMass m w at hcoef
  rw [smul_eq_mul] at h
  rw [Real.rpow_add hr,Real.rpow_two]
  dsimp only [K] at h
  linarith only [h,hcoef]

/-- The Taylor-scale angular comparison error is uniformly bounded. -/
theorem frozenCubicMass_near_scale (m i j k : ℕ) (h₁ : m ≤ i) (h₂ : m ≤ j) (h₃ : m ≤ k)
    {a b c T d z w : ℝ} (ha : |a| ∈ Icc (1/2:ℝ) 2) (hb : |b| ∈ Icc (1/2:ℝ) 2)
    (hc : |c| ∈ Icc (1/2:ℝ) 2) (hT : 1 ≤ T) (hd : d ≤ 64*T^(-3:ℝ))
    (hcut : 2*signedFrequencyRadius T ≤ cubicCutoff m) (hzw : |z-w| ≤ d) :
    frozenCubicMass i j k a b c z (signedFrequencyRadius T) ≤ 4*cubicAngularMass m w+3072*Real.pi := by
  have ht : 0 < T := by linarith
  have hR : 1 ≤ signedFrequencyRadius T := Real.one_le_rpow hT (by norm_num)
  have h := frozenCubicMass_near m i j k h₁ h₂ h₃ ha hb hc hR hcut hzw
  have herr := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (zero_le_one.trans hR) (2+1/16))
  unfold signedFrequencyRadius at herr
  rw [← Real.rpow_mul ht.le,mul_assoc,← Real.rpow_add ht] at herr
  have he := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (-3:ℝ)+(33/32)*(2+1/16) ≤ 0)
  rw [Real.rpow_zero] at he
  have hE := herr.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64))
  unfold signedFrequencyRadius at h ⊢
  rw [← Real.rpow_mul ht.le] at h
  linarith only [h,mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 48*Real.pi by positivity)]

end Favard
#print axioms Favard.frozenCubicMass_near
