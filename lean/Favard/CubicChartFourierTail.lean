import Favard.CubicChartFourier
import Favard.TripleFreezeFinite
import Favard.TripleFreezeLinear
import Favard.CubicCoefficientsMollifier

/-! The frozen conditional law has exactly the required product of Fourier moduli. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal FourierTransform
namespace Favard
open TripleGeometry TripleFreeze

private def tailOfDigits {n : ℕ} (x : AxisDigits 0 n) : Tail :=
  ⟨bitValue x.2.1.val, bitValue x.2.2.1.val, bitValue x.2.2.2.val⟩

private def finiteTailPairs (n : ℕ) :
    Pattern 0 n ≃ (Bits 0 × Bits 0) × (Bits n × Bits n) ×
      (Bits n × Bits n) × (Bits (1+n) × Bits (1+n)) where
  toFun w := ((w.1.1,w.2.1),(w.1.2.2.1,w.2.2.2.1),(w.1.2.1,w.2.2.1),(w.1.2.2.2,w.2.2.2.2))
  invFun p := ((p.1.1,p.2.2.1.1,p.2.1.1,p.2.2.2.1),(p.1.2,p.2.2.1.2,p.2.1.2,p.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def pairFourier (n : ℕ) (z s : ℝ) : ℂ :=
  (4:ℂ)⁻¹^n * ∑ p : Bits n × Bits n,
    fourierAtom (mixed z (bitValue p.1.val) (bitValue p.2.val)) s

private theorem norm_pairFourier (n : ℕ) (z s : ℝ) : ‖pairFourier n z s‖ = cubicProjection n z s :=
  norm_pair_bitFourier n z s

private theorem integral_realization_complex (n : ℕ) (f : Pattern 0 n → ℂ) :
    (∫ ω, f (realization 0 n ω) ∂law) =
      (Fintype.card (Pattern 0 n) : ℂ)⁻¹ * ∑ w : Pattern 0 n, f w := by
  let e := snapshotEquiv 0 n
  let F := fun u => f (e u)
  have hM : Measurable F := measurable_of_countable _
  change (∫ ω, F (snapshot 0 n (0+1+n) ω) ∂law) = _
  rw [← integral_map_of_stronglyMeasurable (measurable_snapshot ..) hM.stronglyMeasurable,
    law_snapshot,integral_fintype .of_finite]
  simp only [Measure.real,uniformOn_univ,Measure.count_singleton,one_div,ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum]
  rw [Fintype.card_congr e]
  exact congrArg _ (e.sum_comp f)

private theorem finite_linearTail_fourier (n : ℕ) (z α r s : ℝ) :
    (∫ ω, fourierAtom
        (linearAt z α r (tailOfDigits (realization 0 n ω).1) (tailOfDigits (realization 0 n ω).2))
        s ∂law) =
      pairFourier n z s * pairFourier n z ((α-1)*s) * pairFourier (1+n) z (-r*s) := by
  classical
  let f (w : Pattern 0 n) := fourierAtom (linearAt z α r (tailOfDigits w.1) (tailOfDigits w.2)) s
  change (∫ ω, f (realization 0 n ω) ∂law) = _
  rw [integral_realization_complex n f]
  have hsum : (∑ w : Pattern 0 n, f w) = ∑ p, f ((finiteTailPairs n).symm p) :=
    ((finiteTailPairs n).symm.sum_comp f).symm
  rw [hsum]
  have hsplit (p : (Bits 0 × Bits 0) × (Bits n × Bits n) ×
      (Bits n × Bits n) × (Bits (1+n) × Bits (1+n))) :
      fourierAtom (linearAt z α r (tailOfDigits ((finiteTailPairs n).symm p).1)
        (tailOfDigits ((finiteTailPairs n).symm p).2)) s =
      fourierAtom (mixed z (bitValue p.2.1.1.val) (bitValue p.2.1.2.val)) s *
      fourierAtom (mixed z (bitValue p.2.2.1.1.val) (bitValue p.2.2.1.2.val)) ((α-1)*s) *
      fourierAtom (mixed z (bitValue p.2.2.2.1.val) (bitValue p.2.2.2.2.val)) (-r*s) := by
    let V := mixed z (bitValue p.2.1.1.val) (bitValue p.2.1.2.val)
    let U := mixed z (bitValue p.2.2.1.1.val) (bitValue p.2.2.1.2.val)
    let W := mixed z (bitValue p.2.2.2.1.val) (bitValue p.2.2.2.2.val)
    change fourierAtom (V - (1-α)*U - r*W) s =
      fourierAtom V s * fourierAtom U ((α-1)*s) * fourierAtom W (-r*s)
    rw [show V - (1-α)*U - r*W = V + (α-1)*U + (-r)*W by ring,
      fourierAtom_add, fourierAtom_add, fourierAtom_mul_left, fourierAtom_mul_left]
  simp only [f, hsplit]
  rw [Fintype.card_congr (finiteTailPairs n)]
  simp only [Fintype.card_prod, card_vector, Fintype.card_fin, pow_zero, one_mul, mul_one]
  simp_rw [Fintype.sum_prod_type]
  simp only [← sum_mul, ← mul_sum, sum_const, card_univ, card_vector, Fintype.card_fin, pow_zero,
    one_smul]
  unfold pairFourier
  simp_rw [Fintype.sum_prod_type]
  push_cast
  have hpair (m : ℕ) : (2:ℂ)^m * (2:ℂ)^m = (4:ℂ)^m := by
    rw [← mul_pow]
    norm_num
  simp only [hpair, mul_inv, ← inv_pow]
  ring

private theorem tendsto_prefix_streamValue (ω : Omega) (a : Fin 2) (b : Fin 4) :
    Tendsto (fun n => bitValue (rowWord n ω a b).val) atTop (𝓝 (streamValue (row ω a b))) := by
  have hK : Tendsto kernelScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hK
  intro n
  let w := row ω a b
  have hf := stream_freezing n w
  have hy := streamValue_unit (fun i => w (i+n))
  rw [Real.dist_eq, prefix_val]
  change |bitValue (streamPrefix n w)-streamValue w| ≤ kernelScale n
  rw [hf, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (kernelScale_pos n),
    abs_of_nonneg hy.1]
  exact mul_le_of_le_one_right (kernelScale_pos n).le hy.2

/-- Exact characteristic modulus of the actual infinite conditional law. -/
theorem norm_lawFourier_linearTailLaw {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1)
    (α r s : ℝ) :
    ‖lawFourier (linearTailLaw z α r) s‖ =
      ‖projectionLawFourierZ z s * projectionLawFourierZ z ((α-1)*s) *
        projectionLawFourierZ z (-r*s)‖ := by
  let A (n : ℕ) : ℂ := ∫ ω, fourierAtom
    (linearAt z α r (tailOfDigits (realization 0 n ω).1) (tailOfDigits (realization 0 n ω).2))
    s ∂law
  have hA : Tendsto A atTop (𝓝 (lawFourier (linearTailLaw z α r) s)) := by
    unfold lawFourier linearTailLaw A
    rw [integral_map (measurable_linearTail z α r).aemeasurable
      (continuous_chartFourierAtom_left s).aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n
      let f (u : Snapshot 0 n (0+1+n)) : ℂ :=
        let w := snapshotEquiv 0 n u
        fourierAtom (linearAt z α r (tailOfDigits w.1) (tailOfDigits w.2)) s
      change AEStronglyMeasurable (fun ω => f (snapshot 0 n (0+1+n) ω)) law
      exact ((measurable_of_countable f).comp (measurable_snapshot ..)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => (norm_fourierAtom _ _).le
    · apply ae_of_all
      intro ω
      apply (continuous_chartFourierAtom_left s).continuousAt.tendsto.comp
      let U (a : Fin 2) := tendsto_prefix_streamValue ω a 1
      let V (a : Fin 2) := tendsto_prefix_streamValue ω a 2
      have hn : Tendsto (fun n : ℕ => 0+1+n) atTop atTop := by
        simpa only [Nat.add_comm] using tendsto_add_atTop_nat (0+1)
      have W (a : Fin 2) := (tendsto_prefix_streamValue ω a 3).comp hn
      have hV := (V 0).const_mul (1-z) |>.sub ((V 1).const_mul z)
      have hU := (U 0).const_mul (1-z) |>.sub ((U 1).const_mul z)
      have hW := (W 0).const_mul (1-z) |>.sub ((W 1).const_mul z)
      simpa only [linearAt, mixed, tail, Nat.add_zero, tailOfDigits, realization, finiteAxis,
        Function.comp_apply] using
        ((hV.sub (hU.const_mul (1-α))).sub (hW.const_mul r))
  have hlimit := (hA.norm : Tendsto (fun n => ‖A n‖) atTop _)
  have he (n : ℕ) : ‖A n‖ =
      cubicProjection n z s*cubicProjection n z ((α-1)*s)*cubicProjection (1+n) z (-r*s) := by
    unfold A
    rw [finite_linearTail_fourier, norm_mul, norm_mul, norm_pairFourier, norm_pairFourier, norm_pairFourier]
  have h0s := tendsto_cubicProjection_norm_projectionLawFourierZ h0 h1 s
  have h1s := tendsto_cubicProjection_norm_projectionLawFourierZ h0 h1 ((α-1)*s)
  have h2s := (tendsto_cubicProjection_norm_projectionLawFourierZ h0 h1 (-r*s)).comp
    (tendsto_add_atTop_nat 1)
  have hlim' : Tendsto (fun n => ‖A n‖) atTop
      (𝓝 (‖projectionLawFourierZ z s‖ * ‖projectionLawFourierZ z ((α-1)*s)‖ *
        ‖projectionLawFourierZ z (-r*s)‖)) := by
    simp_rw [he]
    simpa only [Function.comp_apply, Nat.add_comm 1] using (h0s.mul h1s).mul h2s
  rw [norm_mul, norm_mul]
  exact tendsto_nhds_unique hlimit hlim'

end Favard
