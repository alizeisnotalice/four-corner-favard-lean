import Favard.LaggedSquareMass
import Favard.LaggedActiveGeometry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Integration of the weighted prefix average after the affine spatial
substitution. The full length remains in the slope's Jacobian. -/
noncomputable section
open Finset Set MeasureTheory
open scoped Classical
namespace Favard

theorem laggedWordMass_integral (μ : Measure ℝ) (P : List ℝ)
    (f : List LaggedPair → ℝ → ℝ)
    (hf : ∀ ds, ds.length = P.length → Integrable (f ds) μ) :
    Integrable (fun z => laggedWordMass P (fun ds => f ds z)) μ ∧
      (∫ z, laggedWordMass P (fun ds => f ds z) ∂μ) =
        laggedWordMass P (fun ds => ∫ z, f ds z ∂μ) := by
  induction P generalizing f with
  | nil => exact ⟨hf [] rfl,rfl⟩
  | cons h P ih =>
    let g (d : LaggedPair) (z : ℝ) := laggedWordMass P (fun ds => f (d::ds) z)
    have hg (d : LaggedPair) := ih (fun ds => f (d::ds)) (fun ds hds => hf (d::ds) (by simp [hds]))
    have hi (d : LaggedPair) : Integrable (fun z => laggedPairWeight h d*g d z) μ :=
      (hg d).1.const_mul _
    constructor
    · change Integrable (fun z => ∑ d : LaggedPair, laggedPairWeight h d*g d z) μ
      exact integrable_finsetSum _ (fun d _ => hi d)
    · change (∫ z, ∑ d : LaggedPair, laggedPairWeight h d*g d z ∂μ) =
        ∑ d : LaggedPair, laggedPairWeight h d*laggedWordMass P (fun ds => ∫ z, f (d::ds) z ∂μ)
      rw [integral_finsetSum _ (fun d _ => hi d)]
      refine sum_congr rfl fun d _ => ?_
      rw [integral_const_mul, (show (∫ z, g d z ∂μ) =
        laggedWordMass P (fun ds => ∫ z, f (d::ds) z ∂μ) from (hg d).2)]

theorem laggedJointMass_integral (μ : Measure ℝ) (P : List ℝ)
    (f : DifferenceDigit → List LaggedPair → ℝ → ℝ)
    (hf : ∀ j ds, ds.length = P.length → Integrable (f j ds) μ) :
    Integrable (fun z => laggedJointMass P (fun j ds => f j ds z)) μ ∧
      (∫ z, laggedJointMass P (fun j ds => f j ds z) ∂μ) =
        laggedJointMass P (fun j ds => ∫ z, f j ds z ∂μ) := by
  have h (j : DifferenceDigit) := laggedWordMass_integral μ P (f j) (hf j)
  have hI : Integrable (fun z => ∑ j : DifferenceDigit, laggedWordMass P (fun ds => f j ds z)) μ :=
    integrable_finsetSum _ (fun j _ => (h j).1)
  refine ⟨hI.const_mul _,?_⟩
  unfold laggedJointMass
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => (h j).1)]
  congr 1
  exact sum_congr rfl fun j _ => (h j).2

private theorem laggedTransferDigit_abs (d : Fin 3) : |transferStep d| ≤ 1 := by
  fin_cases d <;> norm_num [transferStep]

private theorem laggedFollow_affineAux (ds : List LaggedPair) (n : ℕ) (a c : ℝ)
    (ha : 10*(4:ℝ)^n+2 ≤ a) (s : LaggedState) (hs : ∀ z, s z = a*z+c) :
    ∃ A C : ℝ, 10*(4:ℝ)^(n+ds.length)+2 ≤ A ∧ ∀ z, laggedFollow ds s z = A*z+C := by
  induction ds generalizing n a c s with
  | nil => exact ⟨a,c,by simpa using ha,hs⟩
  | cons d ds ih =>
    obtain ⟨h₁,h₂⟩ := abs_le.mp (laggedTransferDigit_abs d.1)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (laggedTransferDigit_abs d.2)
    have hh : 10*(4:ℝ)^(n+1)+2 ≤ 4*a+3*transferStep d.1-3*transferStep d.2 := by
      rw [pow_succ]
      linarith only [ha,h₁,h₄]
    have he (z : ℝ) : laggedShiftFamily d s z =
        (4*a+3*transferStep d.1-3*transferStep d.2)*z+(4*c+3*transferStep d.2) := by
      rw [laggedShiftFamily,hs]
      ring
    obtain ⟨A,C,hA,hC⟩ := ih (n+1) _ _ hh _ he
    exact ⟨A,C,(by simpa only [List.length_cons,show n+1+ds.length=n+(ds.length+1) by omega] using hA),hC⟩

theorem laggedFollow_seed_affine (j : DifferenceDigit) (ds : List LaggedPair) :
    ∃ A C : ℝ, 10*(4:ℝ)^ds.length ≤ A ∧ ∀ z, laggedFollow ds (laggedActiveSeed j) z = A*z+C := by
  have h := (abs_le.mp (laggedDigit_abs_le j)).1
  obtain ⟨A,C,hA,hC⟩ := laggedFollow_affineAux ds 0 (3*(5+laggedDigit j)) (-3)
    (by rw [pow_zero]; linarith) (laggedActiveSeed j) (by intro z; unfold laggedActiveSeed; ring)
  simp only [zero_add] at hA
  exact ⟨A,C,by linarith only [hA],hC⟩

set_option maxHeartbeats 500000 in
theorem laggedFollow_seed_integral (j : DifferenceDigit) (ds : List LaggedPair) (I : Set ℝ)
    {M : ℝ → ℝ} (hM : Integrable M) (h₀ : ∀ x, 0 ≤ M x) :
    IntegrableOn (fun z => M (laggedFollow ds (laggedActiveSeed j) z)) I ∧
      (∫ z in I, M (laggedFollow ds (laggedActiveSeed j) z)) ≤
        (kernelScale ds.length/10)*(∫ x, M x) := by
  obtain ⟨A,C,hA,he⟩ := laggedFollow_seed_affine j ds
  have hA₀ : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hfun : (fun z => M (laggedFollow ds (laggedActiveSeed j) z)) = fun z => M (A*z+C) :=
    funext (fun z => congrArg M (he z))
  rw [hfun]
  let N : ℝ → ℝ := fun y => M (y-(-C))
  have hN : Integrable N := Integrable.comp_sub_right hM (-C)
  have hcomp : Integrable (fun z => N (A*z)) :=
    Integrable.comp_mul_left' (g:=N) hN (R:=A) hA₀.ne'
  have hN_eq : (fun z => N (A*z)) = fun z => M (A*z+C) := by simp only [N,sub_neg_eq_add]
  have hi : Integrable (fun z => M (A*z+C)) := hN_eq ▸ hcomp
  refine ⟨hi.integrableOn,?_⟩
  have hmono : (∫ z in I, M (A*z+C)) ≤ ∫ z, M (A*z+C) :=
    setIntegral_le_integral hi (.of_forall fun (x:ℝ) => h₀ (A*x+C)) (s:=I)
  refine hmono.trans ?_
  have htranslate : (∫ u, M (u+C)) = ∫ u, M u := integral_add_right_eq_self M C
  have hi' : (∫ z, M (A*z+C)) = A⁻¹*(∫ u, M u) := by
    have hscale := Measure.integral_comp_mul_left (fun u => M (u+C)) A
    rw [htranslate,abs_of_pos (inv_pos.mpr hA₀),smul_eq_mul] at hscale
    exact hscale
  rw [hi']
  have hp : (4:ℝ)^ds.length*kernelScale ds.length=1 := by
    unfold kernelScale
    rw [← mul_pow]
    norm_num
  have hcross : 10 ≤ kernelScale ds.length*A := by
    have hh := mul_le_mul_of_nonneg_right hA (kernelScale_pos ds.length).le
    rw [mul_assoc,hp,mul_one] at hh
    exact hh.trans_eq (mul_comm _ _)
  have hcoeff : A⁻¹ ≤ kernelScale ds.length/10 := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hA₀ (by norm_num : (0:ℝ)<10)).2
    simpa only [one_mul] using hcross
  exact mul_le_mul_of_nonneg_right hcoeff (integral_nonneg h₀)

end Favard
#print axioms Favard.laggedJointMass_integral
#print axioms Favard.laggedFollow_seed_integral
