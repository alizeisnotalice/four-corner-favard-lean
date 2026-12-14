import Favard.CubicBump
import Favard.TriplePatternsIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The smooth angular majorant in the signed third-moment argument. -/
noncomputable section
open MeasureTheory Set
namespace Favard
open TriplePatterns

/-- The fixed cutoff before dilation about the tiling direction. -/
def signedAngularBump (x : ℝ) : ℝ := 4*cubicBump (256*(x-5/8))

def signedAngularWeight (a z : ℝ) : ℝ := signedAngularBump ((z-1/3)/a)/a

theorem continuous_signedAngularWeight (a : ℝ) : Continuous (signedAngularWeight a) := by
  unfold signedAngularWeight signedAngularBump
  exact (continuous_const.mul (cubicBump_continuous.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const _ |>.sub continuous_const)))).div_const _

theorem signedAngularWeight_nonneg {a : ℝ} (ha : 0 < a) (z : ℝ) :
    0 ≤ signedAngularWeight a z :=
  div_nonneg (mul_nonneg (by norm_num) (cubicBump_nonneg _)) ha.le

theorem signedAngularWeight_le {a : ℝ} (ha : 0 < a) (z : ℝ) :
    signedAngularWeight a z ≤ 4/a := by
  unfold signedAngularWeight signedAngularBump
  exact div_le_div_of_nonneg_right
    (by linarith only [cubicBump_le_one (256*((z-1/3)/a-5/8))]) ha.le

theorem signedAngularWeight_eq_plateau {a z : ℝ} (hz : (z-1/3)/a ∈ Icc (1/4:ℝ) 1) :
    signedAngularWeight a z = 4/a := by
  unfold signedAngularWeight signedAngularBump
  rw [cubicBump_eq_one (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩),mul_one]

theorem signedAngularWeight_eq_zero {a z : ℝ} (ha : 0 < a)
    (hz : z ∉ Icc (1/3+a/10) (1/3+2*a)) : signedAngularWeight a z = 0 := by
  have h : (z-1/3)/a < 1/10 ∨ 2 < (z-1/3)/a := by
    by_contra! hh
    exact hz ⟨by linarith [(le_div_iff₀ ha).mp hh.1],
      by linarith [(div_le_iff₀ ha).mp hh.2]⟩
  unfold signedAngularWeight signedAngularBump
  rw [cubicBump_eq_zero (by rcases h with h|h <;> rw [le_abs] <;> first
    | right; linarith
    | left; linarith)]
  ring

theorem signedAngularWeight_band_support {a z : ℝ} (ha : 0 < a) (ha' : a ≤ 1/12)
    (hz : z ∉ Icc (1/3:ℝ) (1/2)) : signedAngularWeight a z = 0 :=
  signedAngularWeight_eq_zero ha fun h => hz ⟨by linarith [h.1],by linarith [h.2]⟩

theorem signedAngularWeight_lipschitz :
    ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 0<a → ∀ x y : ℝ,
      |signedAngularWeight a x-signedAngularWeight a y| ≤ K/a^2*|x-y| := by
  obtain ⟨K,hK⟩ := cubicBump_lipschitz
  refine ⟨1024*((K:ℝ)+1),by positivity,?_⟩
  intro a ha x y
  let ux := 256*((x-1/3)/a-5/8)
  let uy := 256*((y-1/3)/a-5/8)
  have hg := hK.dist_le_mul ux uy
  rw [Real.dist_eq,Real.dist_eq] at hg
  have he : ux-uy = (256/a)*(x-y) := by dsimp [ux,uy]; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤256/a)] at hg
  have hW : signedAngularWeight a x-signedAngularWeight a y =
      (4/a)*(cubicBump ux-cubicBump uy) := by
    dsimp [signedAngularWeight,signedAngularBump,ux,uy]; ring
  rw [hW,abs_mul,abs_of_nonneg (by positivity : 0≤4/a)]
  calc
    _ ≤ 4/a*((K:ℝ)*(256/a*|x-y|)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 1024*(K:ℝ)/a^2*|x-y| := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)) (abs_nonneg _)

end Favard

namespace Favard
open TriplePatterns MeasureTheory Set

private theorem bandSlope_derivative {z : ℝ} (hz : z < 1) :
    HasDerivAt bandSlope (1/(1-z)^2) z := by
  have h := (hasDerivAt_id z).div ((hasDerivAt_id z).const_sub 1)
    (sub_ne_zero.mpr (ne_of_gt hz))
  change HasDerivAt bandSlope _ z at h
  convert h using 1
  simp only [id_eq]
  ring

private theorem bandSlope_inverse {t : ℝ} (ht : 0 ≤ t) : bandSlope (t/(1+t)) = t := by
  have h₁ : 1+t ≠ 0 := by linarith
  have h₂ : 1-t/(1+t) ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith))
  unfold bandSlope
  apply (div_eq_iff h₂).mpr
  field_simp [h₁]
  ring

/-- The signed cutoff dominates the normalized physical slope integral for
every nonnegative test with integrable weighted pullback. -/
theorem signedAngularWeight_transport {a : ℝ} (ha : 0<a) (ha' : a≤1/12)
    (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hI : Integrable fun z => signedAngularWeight a z*F (bandSlope z)) :
    (∫ t in Ioc (1/2+a) (1/2+2*a), F t)/a ≤
      ∫ z, signedAngularWeight a z*F (bandSlope z) := by
  let u := (1/2+a)/(3/2+a)
  let v := (1/2+2*a)/(3/2+2*a)
  have huv : u ≤ v := by
    dsimp [u,v]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [ha]
  have hv₀ : v ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hu₀ : 1/3 ≤ u := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hIcc (p : ℝ) (hp : p ∈ Icc u v) : p < 1 := by linarith [hp.2]
  have hm : StrictMonoOn bandSlope (Icc u v) := by
    intro x hx y hy hxy
    unfold bandSlope
    rw [div_lt_div_iff₀ (sub_pos.mpr (hIcc x hx)) (sub_pos.mpr (hIcc y hy))]
    linarith only [hxy]
  have hc : ContinuousOn bandSlope (Icc u v) := fun z hz =>
    (bandSlope_derivative (hIcc z hz)).continuousAt.continuousWithinAt
  have hu : bandSlope u = 1/2+a := by
    have H := bandSlope_inverse (t:=1/2+a) (by linarith)
    convert H using 2 <;> ring
  have hv : bandSlope v = 1/2+2*a := by
    have H := bandSlope_inverse (t:=1/2+2*a) (by linarith)
    convert H using 2 <;> ring
  have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
    (fun z hz => (bandSlope_derivative (hIcc z (Ioc_subset_Icc_self hz))).hasDerivWithinAt)
    (hm.monotoneOn.mono Ioc_subset_Icc_self) F
  rw [hc.image_Ioc_of_strictMonoOn huv hm,hu,hv] at hjac
  have hW (z : ℝ) (hz : z ∈ Ioc u v) : signedAngularWeight a z = 4/a := by
    apply signedAngularWeight_eq_plateau
    have hleft : 1/3 + a/4 ≤ u := by
      dsimp [u]
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [mul_nonneg ha.le (show (0:ℝ) ≤ 1/12-a by linarith)]
    have hright : v ≤ 1/3+a := by
      dsimp [v]
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [sq_nonneg a,ha]
    exact ⟨(le_div_iff₀ ha).mpr (by linarith [hz.1]),
      (div_le_iff₀ ha).mpr (by linarith [hz.2])⟩
  let G := fun z => ((1/(1-z)^2)/a)*F (bandSlope z)
  have hdom (z : ℝ) (hz : z ∈ Ioc u v) : G z ≤ signedAngularWeight a z*F (bandSlope z) := by
    have hden : 1/2 ≤ 1-z := by linarith [hz.2,hv₀]
    have hsq : (1/2:ℝ)^2 ≤ (1-z)^2 :=
      pow_le_pow_left₀ (by norm_num) hden 2
    have h₄ : 1/(1-z)^2 ≤ 4 :=
      (div_le_iff₀ (pow_pos (by linarith) _)).mpr (by linarith)
    rw [hW z hz]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₄ ha.le) (hF _)
  rw [hjac, div_eq_mul_inv, ← integral_mul_const]
  simp only [smul_eq_mul]
  have he : (fun z => (1/(1-z)^2)*F (bandSlope z)*a⁻¹) = G := by
    funext z
    unfold G
    rw [div_eq_mul_inv]
    ring
  rw [he]
  by_cases hg : IntegrableOn G (Ioc u v)
  · exact (setIntegral_mono_on hg hI.integrableOn measurableSet_Ioc hdom).trans
      (setIntegral_le_integral hI (ae_of_all _ (fun z => mul_nonneg (signedAngularWeight_nonneg ha z) (hF _))))
  · rw [integral_undef hg]
    exact integral_nonneg (fun z => mul_nonneg (signedAngularWeight_nonneg ha z) (hF _))

end Favard

namespace Favard
open TriplePatterns Set

theorem measurable_signedAngularWeight (a : ℝ) : Measurable (signedAngularWeight a) :=
  (continuous_signedAngularWeight a).measurable

theorem signedAngularWeight_active_tilt {a z : ℝ} (ha : 0 < a) (ha' : a ≤ 1/12)
    (hw : signedAngularWeight a z ≠ 0) :
    1/3 ≤ z ∧ z ≤ 1/2 ∧ 0 ≤ tilt (bandSlope z) ∧ tilt (bandSlope z) ≤ 3*a := by
  have hS : z ∈ Icc (1/3+a/10) (1/3+2*a) := by
    by_contra h
    exact hw (signedAngularWeight_eq_zero ha h)
  have hz₀ : 1/3 ≤ z := by linarith [hS.1]
  have hz₁ : z ≤ 1/2 := by linarith [hS.2]
  have hp : 0 < 1-z := by linarith
  have he : tilt (bandSlope z) = (3*z-1)/2 := by
    unfold tilt bandSlope
    field_simp [hp.ne']
    <;> ring
  rw [he]
  exact ⟨hz₀,hz₁,by linarith,by linarith [hS.2]⟩

end Favard
