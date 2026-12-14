import Favard.LaggedLateSlope
import Favard.LaggedScheduleSound
import Favard.CorrelatedPlanarArchive

/-! Apply the spatial energy estimate at short suffix length, keeping track
of the angular gain and the archived decay normalization. -/

noncomputable section
open Set MeasureTheory Finset
namespace Favard

/-- The uniform late spatial bound needed by the exceptional-set argument. -/
def LaggedLateSpaceBound : Prop :=
  ∃ C > (0:ℝ), ∀ (e : Bool) (h : ℝ) (b : ℕ) {c d : ℝ}, 0 < c → c ≤ d → d < 1 →
    (∫ z in Icc c d, ∫ u, laggedSpaceEnergy e h b u z) ≤
      C*((4:ℝ)^b)^(if e then (3:ℕ) else 1)*CorrelatedPlanar.collision (CorrelatedPlanar.laggedLaw h) b

theorem laggedSlopeAngle_bounds' :
    0 < laggedSlopeAngleLo ∧ laggedSlopeAngleLo < laggedSlopeAngleHi ∧ laggedSlopeAngleHi < 1 := by
  norm_num [laggedAngle]

private theorem laggedTiltSquares_eq (h : ℝ) :
    4*(∑ d : CorrelatedPlanar.Digit, (laggedTiltProb h d.1 d.2)^2) =
      let a := (1/2:ℝ)^(h/192)
      let b := (3/2:ℝ)^(h/192)
      LaggedSchedule.squares a b/(LaggedSchedule.weight a b)^2 := by
  let a := (1/2:ℝ)^(h/192)
  let b := (3/2:ℝ)^(h/192)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hW : 0 < LaggedSchedule.weight a b := by unfold LaggedSchedule.weight; positivity
  have hZ : laggedTiltZ h = LaggedSchedule.weight a b/4 := by
    rw [laggedTiltZ_eq]
    unfold LaggedSchedule.weight
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [laggedTiltProb, div_pow, ← Finset.sum_div]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, (laggedTiltWeight h i j)^2) =
      LaggedSchedule.squares a b/64 := by
    norm_num [Fin.sum_univ_succ, laggedTiltWeight, laggedFlatProb, laggedFlatWeight,
      laggedIndependentProb, laggedPi, LaggedSchedule.squares, a, b]
    ring
  rw [hsum,hZ]
  change _ = LaggedSchedule.squares a b/(LaggedSchedule.weight a b)^2
  field_simp [hW.ne']
  ring

private theorem laggedCollision_decay (h : ℝ) (b : ℕ) {δ : ℝ}
    (hδ : δ ≤ LaggedSchedule.decay h) :
    (4:ℝ)^b*CorrelatedPlanar.collision (CorrelatedPlanar.laggedLaw h) b ≤
      Real.exp (-2*δ*b) := by
  let a := (1/2:ℝ)^(h/192)
  let c := (3/2:ℝ)^(h/192)
  let σ := LaggedSchedule.squares a c/(LaggedSchedule.weight a c)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hσ : 0 < σ := by dsimp [σ,LaggedSchedule.squares,LaggedSchedule.weight]; positivity
  have he : -2*LaggedSchedule.decay h = Real.log σ := by
    change -2*(-Real.log σ/2) = Real.log σ
    ring
  rw [CorrelatedPlanar.laggedLaw_collision, ← mul_pow, laggedTiltSquares_eq]
  change σ^b ≤ _
  rw [← Real.exp_log hσ, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hs : Real.log σ ≤ -2*δ := by linarith only [he,hδ]
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b)).trans_eq (by ring)

private theorem laggedScale_short {n b : ℕ} (hb : b ≤ n) :
    (kernelScale n)^2*((4:ℝ)^b)^3 ≤ (4:ℝ)^b := by
  have hpositive : 0 < (4:ℝ)^b := by positivity
  have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hb
  have h : kernelScale n*(4:ℝ)^b ≤ 1 := by
    unfold kernelScale
    rw [div_pow, one_pow, one_div_mul_eq_div]
    exact (div_le_one (by positivity : 0 < (4:ℝ)^n)).mpr hle
  have hsq := pow_le_pow_left₀ (mul_nonneg (kernelScale_pos _).le hpositive.le) h 2
  calc
    _ = (kernelScale n*(4:ℝ)^b)^2*((4:ℝ)^b) := by ring
    _ ≤ 1^2*((4:ℝ)^b) := mul_le_mul_of_nonneg_right hsq hpositive.le
    _ = _ := by norm_num

def laggedSlopeEnergyFactor (C : ℝ) : ℝ :=
  (25/4)*((2048+1/(laggedSlopeAngleHi-laggedSlopeAngleLo))/5)*(2*C)

theorem laggedSlopeEnergyFactor_pos {C : ℝ} (hC : 0 < C) :
    0 < laggedSlopeEnergyFactor C := by
  have := sub_pos.mpr laggedSlopeAngle_bounds'.2.1
  unfold laggedSlopeEnergyFactor
  positivity

theorem laggedSlope_square_decay {C : ℝ} (hC : 0 < C)
    (hspace : ∀ (e : Bool) (h : ℝ) (b : ℕ) {c d : ℝ}, 0 < c → c ≤ d → d < 1 →
      (∫ z in Icc c d, ∫ u, laggedSpaceEnergy e h b u z) ≤
        C*((4:ℝ)^b)^(if e then (3:ℕ) else 1)*CorrelatedPlanar.collision (CorrelatedPlanar.laggedLaw h) b)
    (P Q : List ℝ) (h : ℝ) (b : ℕ) {K δ : ℝ} (hK : 0 ≤ K)
    (hδ : δ ≤ LaggedSchedule.decay h) (hb : b ≤ Q.length)
    (hcount : ∀ {x y : ℝ}, Icc x y ⊆ Icc laggedSlopeAngleLo laggedSlopeAngleHi →
      y-x ≤ kernelScale Q.length/2048 →
      ∀ z ∈ Icc x y, laggedActiveMass (Icc x y) Q ≤ K*laggedMixedTest (3*z) P tent) :
    Integrable (fun t => laggedSlopeIncrement P Q h b t ^ 2) laggedSlopeMeasure ∧
    (∫ t, laggedSlopeIncrement P Q h b t ^ 2 ∂laggedSlopeMeasure) ≤
      laggedSlopeEnergyFactor C*K^2*Real.exp (-2*δ*b) := by
  obtain ⟨hint,hsq⟩ := laggedSlope_square P Q h b hK hcount
  refine ⟨hint,hsq.trans ?_⟩
  let ρ := CorrelatedPlanar.collision (CorrelatedPlanar.laggedLaw h) b
  let A := (4:ℝ)^b
  let S := (kernelScale Q.length)^2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; rw [CorrelatedPlanar.laggedLaw_collision]; positivity
  have hS : 0 ≤ S := sq_nonneg _
  have hs0 := hspace false h b laggedSlopeAngle_bounds'.1 laggedSlopeAngle_bounds'.2.1.le
    laggedSlopeAngle_bounds'.2.2
  have hs1 := hspace true h b laggedSlopeAngle_bounds'.1 laggedSlopeAngle_bounds'.2.1.le
    laggedSlopeAngle_bounds'.2.2
  simp only [ite_false, ite_true, Bool.false_eq_true, pow_one] at hs0 hs1
  have hshort := laggedScale_short hb
  have hd : (∫ z in Icc laggedSlopeAngleLo laggedSlopeAngleHi, ∫ u,
      laggedSpaceEnergy false h b u z) +
      S*(∫ z in Icc laggedSlopeAngleLo laggedSlopeAngleHi, ∫ u, laggedSpaceEnergy true h b u z) ≤
        2*C*Real.exp (-2*δ*b) := calc
    _ ≤ C*A*ρ+S*(C*A^3*ρ) := add_le_add hs0 (mul_le_mul_of_nonneg_left hs1 hS)
    _ ≤ C*A*ρ+C*A*ρ := by
      refine add_le_add_right ?_ _
      have h := mul_le_mul_of_nonneg_right hshort (mul_nonneg hC.le hρ)
      calc
        S*(C*A^3*ρ) = S*A^3*(C*ρ) := by ring
        _ ≤ A*(C*ρ) := h
        _ = C*A*ρ := by ring
    _ = 2*C*(A*ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (laggedCollision_decay h b hδ) (by positivity)
  have hK' : 0 ≤ (25/4)*(K^2*(2048+1/(laggedSlopeAngleHi-laggedSlopeAngleLo))/5) := by
    have := sub_pos.mpr laggedSlopeAngle_bounds'.2.1
    positivity
  exact (mul_le_mul_of_nonneg_left hd hK').trans_eq (by unfold laggedSlopeEnergyFactor; ring)

end Favard
