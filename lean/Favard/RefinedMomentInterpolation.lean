import Favard.RefinedMomentSplit

/-! Local and angular Hölder at the exact refined exponents. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

private theorem product3_bound {u v w a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    u^a*v^b*w^c ≤ u+v+w := by
  let M := u+v+w
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    _ ≤ M^a*M^b*M^c := by gcongr <;> dsimp [M] <;> linarith
    _ = _ := by rw [← Real.rpow_add_of_nonneg hM ha hb,← Real.rpow_add_of_nonneg hM (add_nonneg ha hb) hc,hs,Real.rpow_one]

theorem refined_normalize_three {u v w U V W a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1) :
    u^a*v^b*w^c ≤ (U^a*V^b*W^c)*(u/U+v/V+w/W) := by
  have h := product3_bound (div_nonneg hu hU.le) (div_nonneg hv hV.le) (div_nonneg hw hW.le) ha hb hc hs
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U^a*V^b*W^c))
  rw [Real.div_rpow hu hU.le,Real.div_rpow hv hV.le,Real.div_rpow hw hW.le]
  exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hU a).ne',(Real.rpow_pos_of_pos hV b).ne',(Real.rpow_pos_of_pos hW c).ne'])

private theorem normalize_two {u v U V a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : 0 < U) (hV : 0 < V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    u^a*v^b ≤ (U^a*V^b)*(u/U+v/V) := by
  have h := product3_bound (div_nonneg hu hU.le) (div_nonneg hv hV.le) (show (0:ℝ)≤0 by norm_num) ha hb
    (show (0:ℝ)≤0 by norm_num) (by simpa using hs)
  simp only [Real.rpow_zero,mul_one,add_zero] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U^a*V^b))
  rw [Real.div_rpow hu hU.le,Real.div_rpow hv hV.le]
  exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hU a).ne',(Real.rpow_pos_of_pos hV b).ne'])

def refinedWeight (Q D R : ℝ) : ℝ := Q*D^(refinedH/3)*R^refinedB

/-- First Hölder inside a bin, with positive rate, bin Fourier average and inverse quota. -/
theorem refined_early_local {Q D R X T F : ℝ} (hQ : 0 ≤ Q) (hD : 0 < D) (hR : 0 < R)
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hF : 0 < F) :
    (Q*T)*(X*T)^(2*refinedH) ≤ F^(1-refinedH) * refinedWeight Q D R *
      (X^2/(D^(1/3:ℝ)*R^(2/3:ℝ)) + T^refinedP/F) := by
  have h := normalize_two (sq_nonneg X) (Real.rpow_nonneg hT refinedP)
    (show 0<D^(1/3:ℝ)*R^(2/3:ℝ) by positivity) hF
    (show 0≤refinedH by norm_num [refinedH]) (show 0≤1-refinedH by norm_num [refinedH]) (by ring)
  have hx : (X^2)^refinedH=X^(2*refinedH) := by rw [←Real.rpow_natCast_mul hX]; norm_num
  have hT' : (T^refinedP)^(1-refinedH)=T*T^(2*refinedH) := by
    rw [←Real.rpow_mul hT,refined_exponents.2.1,Real.rpow_add_of_nonneg hT zero_le_one (by norm_num [refinedH]),Real.rpow_one]
  have hpre : (D^(1/3:ℝ)*R^(2/3:ℝ))^refinedH = D^(refinedH/3)*R^refinedB := by
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hD.le,←Real.rpow_mul hR.le]
    norm_num [refinedH,refinedB]
  rw [hx,hT',hpre] at h
  rw [Real.mul_rpow hX hT]; dsimp [refinedWeight]
  linarith only [mul_le_mul_of_nonneg_left h hQ]

/-- Exact angular factorization retaining the numerator. -/
theorem refined_weight_factorization {Q D R : ℝ} (hQ : 0 < Q) (hD : 0 < D) :
    refinedWeight Q D R = R^refinedB * (Q^refinedP*(Q*D)^refinedR)^refinedA * Q^(1-refinedA-refinedB) := by
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hQ.le hD.le,
    Real.mul_rpow (by positivity) (by positivity)]
  simp only [← Real.rpow_mul hQ.le,← Real.rpow_mul hD.le]
  dsimp [refinedWeight]
  calc
    _ = R^refinedB * D^(refinedR*refinedA) * Q^((refinedP*refinedA+refinedR*refinedA)+(1-refinedA-refinedB)) := by
      norm_num [refinedP,refinedA,refinedB,refinedH,refinedR]; ring
    _ = _ := by rw [Real.rpow_add hQ,Real.rpow_add hQ]; ring

/-- The late terms only need the ordinary relative square and the short inverse moments. -/
theorem refined_late_local {P T X F G : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hF : 0 < F) (hG : 0 < G) :
    P*(X*T)^(2*refinedH) ≤ G^refinedH * F^(1-refinedH) *
      (X^2/G + P^refinedP/F + T^refinedP/F) := by
  have h := refined_normalize_three (sq_nonneg X) (Real.rpow_nonneg hP refinedP) (Real.rpow_nonneg hT refinedP)
    hG hF hF (show 0≤refinedH by norm_num [refinedH]) (show 0≤1/refinedP by norm_num [refinedP])
    (show 0≤2*refinedH/refinedP by norm_num [refinedH,refinedP]) (by norm_num [refinedH,refinedP])
  rw [←Real.rpow_natCast_mul hX,←Real.rpow_mul hP,←Real.rpow_mul hT] at h
  rw [Real.mul_rpow hX hT]
  have h₁ : refinedP*(1/refinedP)=1 := by norm_num [refinedP]
  have h₂ : refinedP*(2*refinedH/refinedP)=2*refinedH := by norm_num [refinedH,refinedP]
  have h₃ : 1/refinedP+2*refinedH/refinedP=1-refinedH := by norm_num [refinedH,refinedP]
  rw [h₁,h₂,Real.rpow_one,mul_assoc (G^refinedH),← Real.rpow_add hF,h₃] at h
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

end Favard
