import Favard.BlockLaplaceTaylor

/-! The single-block contribution to (6), bounded entirely by the signed linear
term, delayed variance defect, ordinary second moments, and the truncated jump. -/
noncomputable section
open Set MeasureTheory Filter Finset
namespace Favard

theorem blockLaplace_taylor_delayed_scalar {x y x₀ q T : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx₀ : 0 ≤ x₀) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    let U := y-x
    |(1-Real.exp (-q*y))-(1-Real.exp (-q*x)) - q*(Real.exp (-q*x)*U) +
      q^2/2*(Real.exp (-q*x₀)*U^2)| ≤
    q^2*(4*q*T*U^2 + 4*(if T < |U| then U^2 else 0) + (x-x₀)^2) := by
  let U := y-x
  let e := Real.exp (-q*x)
  let f := Real.exp (-q*x₀)
  let H := (1-Real.exp (-q*y))-(1-Real.exp (-q*x)) - q*(e*U)
  have hr := blockLaplace_taylor_scalar (mul_nonneg hq hx) (mul_nonneg hq hy)
  dsimp only at hr
  rw [← neg_mul,← neg_mul,← mul_sub,abs_mul,abs_of_nonneg hq] at hr
  have hri : |H+q^2/2*(e*U^2)| ≤ 3*(q*U)^2*min 1 (q*|U|) := by
    convert hr using 2; dsimp [H,U,e]; ring
  have hd := blockLaplace_delay_weight (u:=U) hx hx₀ hq hT
  have ht : U^2*min 1 (q*|U|) ≤ q*T*U^2+(if T < |U| then U^2 else 0) := by
    split_ifs with h
    · nlinarith only [mul_le_of_le_one_right (sq_nonneg U) (min_le_left 1 (q*|U|)),
        mul_nonneg (mul_nonneg hq hT) (sq_nonneg U)]
    · have h' := (min_le_right 1 (q*|U|)).trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hq)
      nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg U)]
  have herr : |H+q^2/2*(f*U^2)| ≤ |H+q^2/2*(e*U^2)| + (q^2/2)*(U^2*|e-f|) := by
    calc
      _ = |(H+q^2/2*(e*U^2)) + (q^2/2*U^2)*(f-e)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ q^2/2*U^2),abs_sub_comm f e]; ring)
  change |H+q^2/2*(f*U^2)| ≤ _
  change U^2*|e-f| ≤ _ at hd
  have ht₀ : 0 ≤ if T < |U| then U^2 else 0 := by split <;> positivity
  nlinarith only [herr,hri,mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*q^2 by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ q^2/2 by positivity),
    mul_nonneg (sq_nonneg q) ht₀, mul_nonneg (sq_nonneg q) (sq_nonneg (x-x₀)),
    mul_nonneg (sq_nonneg q) (mul_nonneg (mul_nonneg hq hT) (sq_nonneg U))]

private theorem block_meas_Z (n : ℕ) (t : ℝ) : Measurable (Z n t) := by
  induction n with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ n ih =>
    simp only [Z]
    exact (((ih.comp (measurable_const.mul measurable_id)).add
      (ih.comp ((measurable_const.mul measurable_id).sub_const _))).add
      (ih.comp ((measurable_const.mul measurable_id).sub_const _))).add
      (ih.comp ((measurable_const.mul measurable_id).sub_const _))

/-- Exact integrable scalar quantities in the step estimate. -/
def blockMultiplicityChange (v u : ℕ) (t x : ℝ) : ℝ := Z v t x-Z u t x

private theorem block_int_sq (v u : ℕ) (t : ℝ) :
    Integrable (fun x => blockMultiplicityChange v u t x ^ 2) := by
  let U := blockMultiplicityChange v u t
  have h : Integrable U := (integrable_Z v t).sub (integrable_Z u t)
  have hbound x : |U x| ≤ 4^v+4^u := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (Z_nonneg _ _ _)]; exact Z_le_pow _ _ _
    · rw [abs_of_nonneg (Z_nonneg _ _ _)]; exact Z_le_pow _ _ _
  simp only [sq]
  exact h.mul_bdd h.aestronglyMeasurable (c:=4^v+4^u) (.of_forall hbound)

private theorem block_weighted {F : ℝ → ℝ} (hF : Integrable F)
    (u : ℕ) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => Real.exp (-q*Z u t x)*F x) := by
  have hm : AEStronglyMeasurable (fun x => Real.exp (-q*Z u t x)) volume :=
    ((measurable_const.mul (block_meas_Z u t)).exp).aestronglyMeasurable
  have h := hF.mul_bdd (g:=fun x => Real.exp (-q*Z u t x)) hm (c:=1)
    (.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Z_nonneg _ _ _))))
  simpa only [mul_comm] using h

def blockJumpSquare (v u : ℕ) (t : ℝ) : ℝ := ∫ x, blockMultiplicityChange v u t x ^ 2

def blockTailSquare (v u : ℕ) (T t : ℝ) : ℝ :=
  ∫ x, if T < |blockMultiplicityChange v u t x| then blockMultiplicityChange v u t x ^ 2 else 0

def blockLinear (u v : ℕ) (t q : ℝ) : ℝ :=
  ∫ x, Real.exp (-q*Z u t x)*blockMultiplicityChange v u t x

def blockDelayedSquare (u₀ u v : ℕ) (t q : ℝ) : ℝ :=
  ∫ x, Real.exp (-q*Z u₀ t x)*(blockMultiplicityChange v u t x)^2

private theorem block_int_tail (v u : ℕ) (T t : ℝ) :
    Integrable (fun x => if T < |blockMultiplicityChange v u t x| then
      blockMultiplicityChange v u t x^2 else 0) := by
  let S := {x | T < |blockMultiplicityChange v u t x|}
  have hU : Measurable (blockMultiplicityChange v u t) := (block_meas_Z v t).sub (block_meas_Z u t)
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hU)
  have hfun : (fun x => if T < |blockMultiplicityChange v u t x| then
      blockMultiplicityChange v u t x^2 else 0) = S.indicator (fun x => blockMultiplicityChange v u t x^2) := by
    funext x
    by_cases hx : T < |blockMultiplicityChange v u t x| <;> simp [S,Set.indicator,hx]
  rw [hfun]
  exact (block_int_sq v u t).indicator hS

set_option maxHeartbeats 450000 in
theorem blockTaylorError_le_delayed (u₀ u v : ℕ) (t : ℝ) {q T : ℝ}
    (hq : 0 ≤ q) (hT : 0 ≤ T) :
    blockTaylorError u v t q ≤ q*|blockLinear u v t q| +
      q^2/2*|blockDelayedSquare u₀ u v t q-2*((v:ℝ)-(u:ℝ))*tilt t*blockGFirst u t q| +
      q^2*(4*q*T*blockJumpSquare v u t + 4*blockTailSquare v u T t + blockJumpSquare u u₀ t) := by
  let U := blockMultiplicityChange v u t
  let J := fun x => if T < |U x| then (U x)^2 else 0
  let D := blockMultiplicityChange u u₀ t
  let V := fun x => Real.exp (-q*Z u₀ t x)*(U x)^2
  let K := fun x => Real.exp (-q*Z u t x)*U x
  let G := fun j x => 1-Real.exp (-q*Z j t x)
  let H := fun x => (G v x-G u x) - q*K x+q^2/2*V x
  let R := fun x => q^2*(4*q*T*(U x)^2+4*J x+(D x)^2)
  have hU := block_int_sq v u t
  have hD := block_int_sq u u₀ t
  have hJ : Integrable J := block_int_tail _ _ _ _
  have hK : Integrable K := block_weighted ((integrable_Z v t).sub (integrable_Z u t)) _ _ hq
  have hV : Integrable V := block_weighted hU _ _ hq
  have hG j : Integrable (G j) := integrable_blockG _ _ hq
  have hGd : Integrable (fun x => G v x-G u x) := (hG v).sub (hG u)
  have hGk : Integrable (fun x => (G v x-G u x)-q*K x) := hGd.sub (hK.const_mul q)
  have hH : Integrable H := hGk.add (hV.const_mul _)
  have hsum : Integrable (fun x => 4*q*T*(U x)^2+4*J x) := (hU.const_mul _).add (hJ.const_mul _)
  have hR : Integrable R := (hsum.add hD).const_mul _
  have hHid : (∫ x, H x) = blockG v t q-blockG u t q-q*blockLinear u v t q +
      q^2/2*blockDelayedSquare u₀ u v t q := by
    dsimp only [H]
    rw [integral_add hGk (hV.const_mul _),integral_sub hGd (hK.const_mul _),
      integral_sub (hG v) (hG u), integral_const_mul,integral_const_mul]
    rfl
  have hRid : (∫ x, R x) = q^2*(4*q*T*blockJumpSquare v u t+4*blockTailSquare v u T t+
      blockJumpSquare u u₀ t) := by
    dsimp only [R]
    rw [integral_const_mul,integral_add hsum hD,
      integral_add (hU.const_mul (4*q*T)) (hJ.const_mul 4),integral_const_mul,integral_const_mul]
    rfl
  have hbound : |∫ x, H x| ≤ ∫ x, R x := by
    apply (norm_integral_le_integral_norm H).trans
    apply integral_mono hH.norm hR
    intro x
    exact blockLaplace_taylor_delayed_scalar (Z_nonneg u t x) (Z_nonneg v t x) (Z_nonneg u₀ t x) hq hT
  rw [hHid,hRid] at hbound
  let c := ((v:ℝ)-(u:ℝ))*tilt t
  let S := blockG v t q-blockG u t q
  let l := blockLinear u v t q
  let z := blockDelayedSquare u₀ u v t q
  let g := blockGFirst u t q
  change |S-q*l+q^2/2*z| ≤ _ at hbound
  change |S+c*q^2*g| ≤ q*|l|+q^2/2*|z-2*((v:ℝ)-(u:ℝ))*tilt t*g|+_
  rw [show 2*((v:ℝ)-(u:ℝ))*tilt t*g = 2*c*g by dsimp [c]; ring]
  calc
    _ = |(q*l+(-(q^2/2))*(z-2*c*g))+(S-q*l+q^2/2*z)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq (by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ q^2/2),abs_of_nonneg hq])) hbound)

end Favard
