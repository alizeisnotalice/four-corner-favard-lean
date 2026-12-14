import Favard.BalancedEndpointEarly
import Favard.BalancedHistoryTiltedReblock

/-! The late increments for actual positive prefixes and all four opposing laws. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.BalancedSchedule
open TiltedPositiveAngular

set_option maxRecDepth 4096

def EndpointLateGood (z : Zone) (n : ℕ) (w t : ℝ) : Prop :=
  (∀ (i : ℕ), i ≤ 192 → ∀ (P : List ℤ) (k : ℕ), shortPrefix 192 P → P.length+k+1 ≤ n → k ≤ P.length →
    |historyIncrement P (i:ℤ) k t| ≤ Real.exp (w/2-endpointGridDecay i*k)) ∧
  (∀ (i : Fin 4) (P : List ℤ) (k : ℕ), shortPrefix 192 P → P.length+k+1 ≤ n →
    |historyIncrement P (endpointOpp i) k t| ≤
      Real.exp (w/2+historyIncrementExponent (endpointOppDecay i) (endpointNu z i) P.length k))

private abbrev EndpointTrial := Fin 193 ⊕ Fin 4
private abbrev EndpointLateKey (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin 193 × Fin (n+1) × EndpointTrial

private def EndpointLateKey.prefix {n : ℕ} (q : EndpointLateKey n) : List ℤ :=
  List.replicate q.1 192 ++ List.replicate q.2.1 (q.2.2.1.val:ℤ)
private abbrev EndpointLateKey.length {n : ℕ} (q : EndpointLateKey n) : ℕ := q.2.2.2.1.val
private abbrev EndpointLateKey.trial {n : ℕ} (q : EndpointLateKey n) : EndpointTrial := q.2.2.2.2

private def EndpointTrial.law : EndpointTrial → ℤ
  | Sum.inl i => i.val
  | Sum.inr i => endpointOpp i
private def EndpointTrial.decay : EndpointTrial → ℝ
  | Sum.inl i => endpointGridDecay i.val
  | Sum.inr i => endpointOppDecay i
private def EndpointTrial.nu (z : Zone) : EndpointTrial → ℝ
  | Sum.inl _ => 0
  | Sum.inr i => endpointNu z i
private def EndpointTrial.depth (tr : EndpointTrial) (m k : ℕ) : ℕ :=
  match tr with
  | Sum.inl _ => min k m
  | Sum.inr _ => k

private theorem endpoint_decays {z : Zone} (hz : z = zone1 ∨ z = zone2) (tr : EndpointTrial) :
    0 < tr.decay ∧ tr.decay ≤ tiltDecay tr.law ∧ 0 ≤ tr.nu z := by
  cases tr with
  | inl i =>
    have hd := grid_positive_decay i
    simpa only [EndpointTrial.decay,EndpointTrial.law,EndpointTrial.nu,dLower,Rat.cast_div,
      Rat.cast_natCast,and_true,le_refl] using hd
  | inr i =>
    have hd := opponent_positive_decay hz i
    have h := hd.1.trans hd.2.1
    simpa only [EndpointTrial.decay,EndpointTrial.law,EndpointTrial.nu,dLower,Rat.cast_div,Rat.cast_natCast] using
      And.intro h (And.intro hd.2.2 hd.1.le)

/-- Chebyshev on a finite family of positive prefixes and reblocked opposing runs. -/
theorem endpointLate_of_active {a b L K A J : ℝ} {z : Zone}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hz : z = zone1 ∨ z = zone2)
    (hstrip : Icc (normShift a) (normShift b) ⊆ strip) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hA : EndpointActiveEstimates a b z L K A J) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (w : ℝ), ∃ bad : Set ℝ,
      (endpointMeasure a b).real bad ≤ C*((n:ℝ)+1)^3*Real.exp (-w) ∧
      ∀ t ∉ bad, EndpointLateGood z n w t := by
  let M := 4*K+J
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let B := (4/3)*(40*(M/4)^2*(128/3+1/(normShift b-normShift a))*endpointEnergyConstant)
  have hB : 0 ≤ B := by
    have hX := endpoint_mesh_pos ((by norm_num : (0:ℝ) ≤ 1/2).trans ha.le) hab
    have hE := endpointEnergyConstant_pos
    dsimp [B]
    positivity
  let D (tr : EndpointTrial) := B*Real.exp (tiltDecay tr.law+tr.nu z)
  have hD (tr : EndpointTrial) : 0 ≤ D tr := mul_nonneg hB (Real.exp_pos _).le
  let C := ∑ tr, D tr
  have hC : 0 ≤ C := sum_nonneg fun i _ => hD i
  refine ⟨38021*C,by positivity,?_⟩
  intro n w
  let θ (q : EndpointLateKey n) := q.trial.depth q.prefix.length q.length
  let F (q : EndpointLateKey n) := historyIncrement q.prefix q.trial.law (θ q)
  let e (q : EndpointLateKey n) := historyIncrementExponent q.trial.decay (q.trial.nu z) q.prefix.length (θ q)
  let bad (q : EndpointLateKey n) := {t | Real.exp (w/2+e q) < |F q t|}
  have hsingle (q : EndpointLateKey n) : (endpointMeasure a b).real (bad q) ≤ C*Real.exp (-w) := by
    have hP : shortPrefix 192 q.prefix := ⟨q.1,q.2.1,q.2.2.1,Nat.le_of_lt_succ q.2.2.1.isLt,rfl⟩
    have hd := endpoint_decays hz q.trial
    have hν : 0 ≤ tiltDecay q.trial.law+q.trial.nu z := by linarith only [hd.1,hd.2.1,hd.2.2]
    have hmass (v : ℕ) (x y : ℝ) (hv : v=0 ∨ q.prefix.length < θ q) (hxy : x ≤ y)
        (hs : Icc x y ⊆ Icc (normShift a) (normShift b))
        (hwid : y-x ≤ 3/(128*(4:ℝ)^(q.prefix.length+v))) (U : ℝ) (hu : U ∈ Icc x y) :
        activeMass (Icc x y) (q.prefix++List.replicate v q.trial.law) ≤
          M*Real.exp (q.trial.nu z*v)*historyDU q.prefix U := by
      have hdiam : EndpointBinBound (q.prefix.length+v) (Icc x y) := by
        intro u hu v hv
        exact (abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩ : |u-v| ≤ y-x).trans hwid
      cases htr : q.trial with
      | inl i =>
        have hv₀ : v=0 := hv.resolve_right (by simp [θ,htr,EndpointTrial.depth])
        subst v
        simp only [List.replicate_zero,List.append_nil,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
        have hh := hA.active _ hP hs (by simpa using hdiam) _ hu
        exact hh.trans (by dsimp [M]; nlinarith only [mul_nonneg hJ (historyDU_nonneg q.prefix U)])
      | inr i =>
        rw [EndpointTrial.law,EndpointTrial.nu]
        exact (hA.reblocked _ hP i v hs hdiam _ hu).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 4*K))
            (Real.exp_pos _).le) (historyDU_nonneg _ _))
    have hsq := endpoint_square_slope q.prefix q.trial.law (θ q) ha hab hb hM hν hstrip
      (fun v x y hv hxy hs hw U hu => hmass v x y hv hxy hs hw U hu)
    apply historyIncrement_chebyshev ha hab.le hb q.prefix q.trial.law (θ q)
    refine hsq.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le hC)
    · exact single_le_sum (fun j _ => hD j) (mem_univ q.trial)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (historyIncrementExponent_antitone (ν:=q.trial.nu z) hd.2.1 _ _) (by norm_num)
  refine ⟨⋃ q, bad q, ?_,?_⟩
  · apply (measureReal_iUnion_fintype_le bad).trans
    calc
      _ ≤ ∑ _ : EndpointLateKey n, C*Real.exp (-w) := sum_le_sum fun q _ => hsingle q
      _ = _ := by simp only [sum_const,card_univ,EndpointLateKey,EndpointTrial,Fintype.card_prod,
          Fintype.card_fin,Fintype.card_sum,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_succ,pow_zero]; ring
  · intro t ht
    constructor
    · intro i hi P k hP hn hk
      obtain ⟨j,l,r,hr,rfl⟩ := hP
      have hn' : j+l+k+1 ≤ n := by simpa using hn
      let q : EndpointLateKey n := (⟨j,by omega⟩,⟨l,by omega⟩,⟨r,by omega⟩,⟨k,by omega⟩,Sum.inl ⟨i,by omega⟩)
      have hGood : |F q t| ≤ Real.exp (w/2+e q) :=
        le_of_not_gt (fun h => ht (mem_iUnion.mpr ⟨q,show t ∈ bad q from h⟩))
      change |historyIncrement (List.replicate j 192++List.replicate l (r:ℤ)) (i:ℤ)
        (min k (List.replicate j (192:ℤ)++List.replicate l (r:ℤ)).length) t| ≤
        Real.exp (w/2+historyIncrementExponent (endpointGridDecay i) 0
          (List.replicate j (192:ℤ)++List.replicate l (r:ℤ)).length
          (min k (List.replicate j (192:ℤ)++List.replicate l (r:ℤ)).length)) at hGood
      rw [min_eq_left hk,historyIncrementExponent,ite_eq_left hk] at hGood
      simpa only [sub_eq_add_neg,neg_mul] using hGood
    · intro i P k hP hn
      obtain ⟨j,l,r,hr,rfl⟩ := hP
      have hn' : j+l+k+1 ≤ n := by simpa using hn
      let q : EndpointLateKey n := (⟨j,by omega⟩,⟨l,by omega⟩,⟨r,by omega⟩,⟨k,by omega⟩,Sum.inr i)
      exact le_of_not_gt (fun h => ht (mem_iUnion.mpr ⟨q,show t ∈ bad q from h⟩))

end Favard.BalancedSchedule
