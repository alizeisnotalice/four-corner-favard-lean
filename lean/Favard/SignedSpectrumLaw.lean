import Favard.SignedSpectrumAngle
import Favard.CubicInfiniteFinite
import Favard.CubicSpectrumCutoff

/-! The three independent two-coordinate digit pairs of the true linearized
law, including unequal remaining lengths and the reflected axis. -/
noncomputable section
open Finset Set MeasureTheory
namespace Favard.TripleGeometry

abbrev SignedTailPair (i : ℕ) := Bits i × Bits i
abbrev SignedTailSample (i j k : ℕ) := SignedTailPair i × SignedTailPair j × SignedTailPair k

def signedTailX {i j k : ℕ} (t : SignedTailSample i j k) : Tail :=
  ⟨bitValue t.2.1.1.val,bitValue t.1.1.val,bitValue t.2.2.1.val⟩
def signedTailY {i j k : ℕ} (t : SignedTailSample i j k) : Tail :=
  ⟨bitValue t.2.1.2.val,bitValue t.1.2.val,bitValue t.2.2.2.val⟩

def frozenTailScalar {i j k : ℕ} (a b c z : ℝ) (t : SignedTailSample i j k) :=
  a*mixed z (signedTailX t).V (signedTailY t).V+b*mixed z (signedTailX t).U (signedTailY t).U+
    c*mixed z (signedTailX t).W (signedTailY t).W

theorem frozenTailScalar_chart {i j k : ℕ} (g : ℝ) (x y : Axis) (t : SignedTailSample i j k) :
    frozenTailScalar 1 (-(1-g*r g x y)) (-r g x y) (zZero g x y) t =
      firstVariation g x y (signedTailX t) (signedTailY t) := by
  unfold frozenTailScalar firstVariation
  ring

def signedTailWeight (i j k : ℕ) : ℝ := (4:ℝ)⁻¹^(i+j+k)

def frozenTailCharacteristic (i j k : ℕ) (a b c z s : ℝ) : ℂ :=
  ∑ t : SignedTailSample i j k, (signedTailWeight i j k : ℂ)*fourierAtom (frozenTailScalar a b c z t) s

theorem signedTailPair_card (n : ℕ) : Fintype.card (SignedTailPair n) = 4^n := by
  have hn : Fintype.card (Bits n) = 2^n := by simp [Bits,Bit,card_vector]
  unfold SignedTailPair
  rw [Fintype.card_prod, hn, ← mul_pow]
  norm_num

theorem signedTailWeight_sum (i j k : ℕ) :
    (∑ _t : SignedTailSample i j k, signedTailWeight i j k) = 1 := by
  have hcard : Fintype.card (SignedTailSample i j k) = 4^(i+j+k) := by
    unfold SignedTailSample
    rw [Fintype.card_prod (SignedTailPair i) (SignedTailPair j × SignedTailPair k),
      Fintype.card_prod (SignedTailPair j) (SignedTailPair k), signedTailPair_card, signedTailPair_card,
      signedTailPair_card, ← pow_add, ← pow_add]
    congr 1
    omega
  simp only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,signedTailWeight,inv_pow]
  exact mul_inv_cancel₀ (by positivity)

theorem frozenTailCharacteristic_continuous (i j k : ℕ) (a b c z : ℝ) :
    Continuous (frozenTailCharacteristic i j k a b c z) := by
  unfold frozenTailCharacteristic fourierAtom phaseRate
  fun_prop

theorem norm_frozenTailCharacteristic (i j k : ℕ) (a b c z s : ℝ) :
    ‖frozenTailCharacteristic i j k a b c z s‖ = frozenCubicModulus i j k a b c z s := by
  let f (n : ℕ) (r : ℝ) (v : SignedTailPair n) := fourierAtom (mixed z (bitValue v.1.val) (bitValue v.2.val)) (r*s)
  have hsplit (t : SignedTailSample i j k) : fourierAtom (frozenTailScalar a b c z t) s =
      f i a t.1 * f j b t.2.1 * f k c t.2.2 := by
    unfold frozenTailScalar signedTailX signedTailY f
    simp only [fourierAtom_add,fourierAtom_mul_left]
  have he : frozenTailCharacteristic i j k a b c z s =
      ((4:ℂ)⁻¹^i*∑ v, f i a v)*((4:ℂ)⁻¹^j*∑ v, f j b v)*((4:ℂ)⁻¹^k*∑ v, f k c v) := by
    unfold frozenTailCharacteristic
    simp_rw [hsplit]
    rw [← mul_sum]
    have hseparate : (∑ t : SignedTailSample i j k, f i a t.1 * f j b t.2.1 * f k c t.2.2) =
        (∑ v, f i a v)*(∑ v, f j b v)*(∑ v, f k c v) := by
      calc
        _ = ∑ v : SignedTailPair i, ∑ w : SignedTailPair j, ∑ u : SignedTailPair k, f i a v*f j b w*f k c u := by
          change (∑ t : SignedTailPair i × (SignedTailPair j × SignedTailPair k),
            f i a t.1 * f j b t.2.1 * f k c t.2.2) = _
          rw [Fintype.sum_prod_type]
          apply sum_congr rfl
          intro v _
          rw [Fintype.sum_prod_type]
        _ = _ := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [hseparate]
    simp only [signedTailWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat, pow_add]
    ring
  have h (n : ℕ) (r : ℝ) : ‖(4:ℂ)⁻¹^n*∑ v, f n r v‖ = cubicProjection n z (r*s) :=
    norm_pair_bitFourier n z (r*s)
  rw [he,norm_mul,norm_mul,h,h,h]
  rfl

theorem norm_frozenTailCharacteristic_le_one (i j k : ℕ) (a b c z s : ℝ) :
    ‖frozenTailCharacteristic i j k a b c z s‖ ≤ 1 := by
  rw [norm_frozenTailCharacteristic,frozenCubicModulus]
  refine (mul_le_of_le_one_right (mul_nonneg (cubicProjection_nonneg _ _ _) (cubicProjection_nonneg _ _ _))
    (cubicProjection_le_one _ _ _)).trans ?_
  exact (mul_le_of_le_one_right (cubicProjection_nonneg _ _ _) (cubicProjection_le_one _ _ _)).trans (cubicProjection_le_one _ _ _)

theorem signedLowMass_frozenTailCharacteristic (i j k : ℕ) (a b c z : ℝ) {T : ℝ} (hT : 0 < T) :
    signedLowMass T (frozenTailCharacteristic i j k a b c z) =
      frozenCubicMass i j k a b c z (signedFrequencyRadius T) := by
  have hR : 0 < signedFrequencyRadius T := Real.rpow_pos_of_pos hT _
  unfold signedLowMass frozenCubicMass
  rw [intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc]
  simp_rw [norm_frozenTailCharacteristic]

/-- Signed-triples (7) prior to averaging in the active prefix. The three
coefficients are the actual chart coefficients and the tail lengths are b,b,k+b. -/
theorem signedLowMass_chart_near (b k : ℕ) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4)
    {x y : Axis} (hx : x.Admissible g) (hy : y.Admissible g)
    {d w : ℝ} (hd : d ≤ 64*((4:ℝ)^b)^(-3:ℝ)) (hw : |zZero g x y-w| ≤ d) :
    signedLowMass ((4:ℝ)^b) (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g x y)) (-r g x y) (zZero g x y)) ≤
      4*cubicAngularMass b w + 3072*Real.pi := by
  have ht : (1:ℝ) ≤ 4^b := one_le_pow₀ (by norm_num)
  rw [signedLowMass_frozenTailCharacteristic _ _ _ _ _ _ _ (zero_lt_one.trans_le ht)]
  obtain ⟨ha,hb,hc⟩ := variation_coefficients hg hg' hx hy
  apply frozenCubicMass_near_scale b b b (k+b) le_rfl le_rfl (by omega) ha hb hc ht hd _ hw
  unfold signedFrequencyRadius cubicCutoff
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (b:ℝ) (33/32)]
  linarith only [show (0:ℝ) ≤ 4^((33/32:ℝ)*b) by positivity]

end Favard.TripleGeometry
