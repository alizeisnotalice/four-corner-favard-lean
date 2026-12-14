import Favard.BalancedHistoryTiltedEnergy
import Favard.BalancedHistoryIncrementException
import Favard.TiltedPositiveAngularMoment
import Favard.InverseSlopeMap

/-! Midpoint reblocking of the endpoint square bound, retaining the original
density normalizer under negative transfer laws. -/
noncomputable section
open MeasureTheory Set
namespace Favard.TiltedPositiveAngular
open BalancedSchedule

theorem historyAnchoredIncrementU_reblock (P : List ℤ) (h : ℤ) (v l : ℕ) (U : ℝ) :
    historyAnchoredIncrementU P (P++List.replicate v h) h l U = historyIncrementU P h (v+l) U := by
  rw [← historyAnchoredIncrementU_self]
  simp only [historyAnchoredIncrementU,List.append_assoc,← List.replicate_add,Nat.add_assoc]

theorem endpoint_long_square {a b C ν : ℝ} (hab : a < b)
    (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C) (P : List ℤ) (h : ℤ) (k : ℕ)
    (hk : P.length < k) (hν : 0 ≤ tiltDecay h+ν)
    (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P U)
    (hMass : ∀ v c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      d-c ≤ 3/(128*(4:ℝ)^(P.length+v)) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) (P++List.replicate v h) ≤
        C*Real.exp (ν*v)*historyDU P U)
    (hInt : IntegrableOn (fun U => historyIncrementU P h k U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyIncrementU P h k U ^ 2) ≤
      (40*(C/4)^2*(128/3+1/(b-a))*endpointEnergyConstant*Real.exp (tiltDecay h+ν))*
        Real.exp (2*historyIncrementExponent (tiltDecay h) ν P.length k) := by
  let v := (k-P.length+1)/2
  let l := k-v
  let Q := P++List.replicate v h
  have hlen : Q.length = P.length+v := by simp [Q]
  have hsplit : v+l = k := by dsimp [l,v]; omega
  have hl : l ≤ Q.length := by rw [hlen]; dsimp [l,v]; omega
  have hv : (2:ℝ)*(v:ℝ) ≤ (k:ℝ)-(P.length:ℝ)+1 := by
    have hh : 2*v+P.length ≤ k+1 := by dsimp [v]; omega
    have hh' : (2:ℝ)*(v:ℝ)+(P.length:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hh
    linarith only [hh']
  have hs : (v:ℝ)+(l:ℝ) = k := by exact_mod_cast hsplit
  have hExp : 2*(ν*v)-2*tiltDecay h*l ≤ tiltDecay h+ν+
      2*historyIncrementExponent (tiltDecay h) ν P.length k := by
    rw [historyIncrementExponent,ite_eq_right (not_le.mpr hk), show (l:ℝ) = (k:ℝ)-v by linarith only [hs]]
    nlinarith only [mul_le_mul_of_nonneg_left hv hν]
  have he (U : ℝ) : historyAnchoredIncrementU P Q h l U = historyIncrementU P h k U := by
    dsimp only [Q]
    rw [historyAnchoredIncrementU_reblock,hsplit]
  have hInt' : IntegrableOn (fun U => historyAnchoredIncrementU P Q h l U ^ 2) (Set.Icc a b) := by
    simpa only [he] using hInt
  have hM : ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b → d-c ≤ 3/(128*(4:ℝ)^Q.length) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) Q ≤ C*Real.exp (ν*v)*historyDU P U := by
    intro c d hcd hsub hwidth U hU
    exact hMass v c d hcd hsub (hlen ▸ hwidth) U hU
  have hh := endpoint_anchored_square hab hstrip (mul_nonneg hC (Real.exp_pos _).le)
    P Q h l hl hD hM hInt'
  simp only [he] at hh
  refine hh.trans ?_
  calc
    _ = (40*(C/4)^2*(128/3+1/(b-a))*endpointEnergyConstant)*
        Real.exp (2*(ν*v)-2*tiltDecay h*l) := by
      rw [show ((C*Real.exp (ν*(v:ℝ)))/4)^2 = (C/4)^2*(Real.exp (ν*v))^2 by ring,
        ← Real.exp_nat_mul,show 2*(ν*(v:ℝ))-2*tiltDecay h*l = 2*(ν*v)+(-2*tiltDecay h*l) by ring,
        Real.exp_add]
      ring
    _ ≤ (40*(C/4)^2*(128/3+1/(b-a))*endpointEnergyConstant)*
        Real.exp (tiltDecay h+ν+2*historyIncrementExponent (tiltDecay h) ν P.length k) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
        (by have := endpointEnergyConstant_pos; positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem historyIncrementU_normShift (P : List ℤ) (h : ℤ) (k : ℕ) (t : ℝ) :
    historyIncrementU P h k (normShift t) = historyIncrement P h k t := by
  simp only [historyIncrementU,historyIncrement,historyRU_normShift]

theorem historyIncrementU_continuousOn (P : List ℤ) (h : ℤ) (k : ℕ) :
    ContinuousOn (historyIncrementU P h k) strip :=
  (historyRU_continuousOn P h (k+1)).sub (historyRU_continuousOn P h k)

theorem historyIncrementU_integrableOn (P : List ℤ) (h : ℤ) (k : ℕ) {a b : ℝ}
    (hstrip : Set.Icc a b ⊆ strip) :
    IntegrableOn (fun U => historyIncrementU P h k U ^ 2) (Set.Icc a b) :=
  (((historyIncrementU_continuousOn P h k).mono hstrip).pow 2).integrableOn_compact isCompact_Icc

/-- The original squared angular integral costs at most 4/3 times its
counterpart in the transfer coordinate. -/
theorem historyIncrement_square_slope (P : List ℤ) (h : ℤ) (k : ℕ)
    {a b : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hstrip : Set.Icc (normShift a) (normShift b) ⊆ strip) :
    (∫ t in Set.Ioc a b, |historyIncrement P h k t|^2) ≤
      (4/3)*(∫ U in Set.Icc (normShift a) (normShift b), historyIncrementU P h k U ^ 2) := by
  let c := a/(1+a)
  let d := b/(1+b)
  let F (U : ℝ) := historyIncrementU P h k U ^ 2
  have hcs : (3:ℝ)*c = normShift a := by unfold c normShift; ring
  have hds : (3:ℝ)*d = normShift b := by unfold d normShift; ring
  have hcd : c < d := (compact_slope_endpoints ha hab hb).2.1
  have hF : ContinuousOn F (Set.Icc (normShift a) (normShift b)) :=
    ((historyIncrementU_continuousOn P h k).mono hstrip).pow 2
  have hcF : ContinuousOn (fun z => F (3*z)) (Set.Icc c d) := by
    have hc3 : Continuous (fun z : ℝ => (3:ℝ)*z) := (continuous_const (y:=(3:ℝ))).mul continuous_id
    refine hF.comp hc3.continuousOn ?_
    intro z hz
    rw [← hcs,← hds]
    exact ⟨mul_le_mul_of_nonneg_left hz.1 (by norm_num),mul_le_mul_of_nonneg_left hz.2 (by norm_num)⟩
  have hs := (compact_slope_integral_compare ha.le hab.le hb hcF (fun _ _ => sq_nonneg _)).2
  have hEq : (∫ t in Set.Ioc a b, |historyIncrement P h k t|^2) =
      ∫ t in Set.Icc a b, F (3*(t/(1+t))) := by
    rw [← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    change |historyIncrement P h k t|^2 = F (3*(t/(1+t)))
    have he : (3:ℝ)*(t/(1+t)) = normShift t := by unfold normShift; ring
    rw [he,sq_abs]
    exact (congrArg (· ^ 2) (historyIncrementU_normShift P h k t)).symm
  have hx : (∫ z in Set.Icc c d, F (3*z)) =
      (1/3)*(∫ U in Set.Icc (normShift a) (normShift b), F U) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd.le,
      intervalIntegral.integral_comp_mul_left F (by norm_num : (3:ℝ) ≠ 0),hcs,hds,
      intervalIntegral.integral_of_le (by rw [← hcs,← hds]; linarith only [hcd]),
      ← integral_Icc_eq_integral_Ioc,smul_eq_mul,one_div]
  rw [hEq]
  refine hs.trans_eq ?_
  rw [hx]
  ring

/-- Equation (7) in the original angular coordinate. The short and reblocked
active-mass hypotheses are exactly the two geometric comparisons in the proof. -/
theorem endpoint_square_slope (P : List ℤ) (h : ℤ) (k : ℕ) {a b C ν : ℝ}
    (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) (hC : 0 ≤ C)
    (hν : 0 ≤ tiltDecay h+ν)
    (hstrip : Set.Icc (normShift a) (normShift b) ⊆ strip)
    (hMass : ∀ v c d, (v = 0 ∨ P.length < k) → c ≤ d →
      Set.Icc c d ⊆ Set.Icc (normShift a) (normShift b) →
      d-c ≤ 3/(128*(4:ℝ)^(P.length+v)) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) (P++List.replicate v h) ≤
        C*Real.exp (ν*v)*historyDU P U) :
    (∫ t in Set.Ioc a b, |historyIncrement P h k t|^2) ≤
      ((4/3)*(40*(C/4)^2*(128/3+1/(normShift b-normShift a))*endpointEnergyConstant)*
        Real.exp (tiltDecay h+ν))*
        Real.exp (2*historyIncrementExponent (tiltDecay h) ν P.length k) := by
  let K := 40*(C/4)^2*(128/3+1/(normShift b-normShift a))*endpointEnergyConstant
  have hab' : normShift a < normShift b := by
    have hh := (compact_slope_endpoints ha hab hb).2.1
    have hEq (s : ℝ) : normShift s = 3*(s/(1+s)) := by unfold normShift; ring
    rw [hEq,hEq]
    exact mul_lt_mul_of_pos_left hh (by norm_num)
  have hK : 0 ≤ K := by
    have := sub_pos.mpr hab'
    have := endpointEnergyConstant_pos
    dsimp [K]
    positivity
  have hLong : (∫ U in Set.Icc (normShift a) (normShift b), historyIncrementU P h k U ^ 2) ≤
      (K*Real.exp (tiltDecay h+ν))*Real.exp (2*historyIncrementExponent (tiltDecay h) ν P.length k) := by
    by_cases hk : k ≤ P.length
    · rw [historyIncrementExponent,ite_eq_left hk,show 2*(-tiltDecay h*k) = -2*tiltDecay h*k by ring]
      have hM (c d : ℝ) (hcd : c ≤ d) (hsub : Set.Icc c d ⊆ Set.Icc (normShift a) (normShift b))
          (hwidth : d-c ≤ 3/(128*(4:ℝ)^P.length)) (U : ℝ) (hU : U ∈ Set.Icc c d) :
          activeMass (Set.Icc c d) P ≤ C*historyDU P U := by
        simpa only [Nat.add_zero,List.replicate_zero,List.append_nil,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using
          hMass 0 c d (Or.inl rfl) hcd hsub (by simpa using hwidth) U hU
      have hs := endpoint_short_square hab' hstrip hC P h k hk
        (fun U hU => historyDU_pos P (hstrip hU)) hM (historyIncrementU_integrableOn P h k hstrip)
      refine hs.trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK (Real.one_le_exp hν)) (Real.exp_pos _).le
    · exact endpoint_long_square hab' hstrip hC P h k (lt_of_not_ge hk) hν
        (fun U hU => historyDU_pos P (hstrip hU))
        (fun v c d => hMass v c d (Or.inr (lt_of_not_ge hk))) (historyIncrementU_integrableOn P h k hstrip)
  exact (historyIncrement_square_slope P h k ha hab hb hstrip).trans
    ((mul_le_mul_of_nonneg_left hLong (by norm_num : (0:ℝ) ≤ 4/3)).trans_eq (by dsimp [K]; ring))

theorem historyIncrementExponent_antitone {d D ν : ℝ} (hd : d ≤ D) (m k : ℕ) :
    historyIncrementExponent D ν m k ≤ historyIncrementExponent d ν m k := by
  unfold historyIncrementExponent
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk,ite_eq_left hk]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hd) (by positivity)
  · rw [ite_eq_right hk,ite_eq_right hk]
    have hm := mul_nonneg (sub_nonneg.mpr hd) (show (0:ℝ) ≤ m by positivity)
    have hk := mul_nonneg (sub_nonneg.mpr hd) (show (0:ℝ) ≤ k by positivity)
    nlinarith only [hm,hk]

/-- The same exceptional set treats every legal bounded-piece history and
trial length. The exact digit collision rate may be replaced by a certified
lower enclosure for the decay exponent. -/
theorem endpoint_simultaneous_exception {a b K : ℝ} (ha : 1/2 < a)
    (hab : a < b) (hb : b ≤ 1) (hK : 0 ≤ K)
    (hstrip : Set.Icc (normShift a) (normShift b) ⊆ strip)
    {alphabet pieces n : ℕ} (symbol : Fin alphabet → ℤ)
    (d ν : ℤ → ℝ) (longLaw : ℤ → Prop) (w : ℝ)
    (hd : ∀ j, d (symbol j) ≤ tiltDecay (symbol j))
    (hν : ∀ j, 0 ≤ tiltDecay (symbol j)+ν (symbol j))
    (hMass : ∀ (p : PieceCodes alphabet n pieces) (j : Fin alphabet) (k : Fin (n+2)),
      let P := decodePieces symbol p
      let h := symbol j
      P.length+k.val+1 ≤ n → (k.val ≤ P.length ∨ longLaw h) →
      ∀ v c d', (v = 0 ∨ P.length < k.val) → c ≤ d' →
      Set.Icc c d' ⊆ Set.Icc (normShift a) (normShift b) →
      d'-c ≤ 3/(128*(4:ℝ)^(P.length+v)) →
      ∀ U ∈ Set.Icc c d', activeMass (Set.Icc c d') (P++List.replicate v h) ≤
        K*Real.exp (ν h*v)*historyDU P U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ bad : Set ℝ, (volume.restrict (Set.Ioc a b)).real bad ≤
        C*(2*(alphabet:ℝ))^(pieces+1)*((n:ℝ)+1)^(pieces+1)*Real.exp (-w) ∧
      ∀ (p : PieceCodes alphabet n pieces) (j : Fin alphabet) (k : Fin (n+2)),
      let P := decodePieces symbol p
      let h := symbol j
      P.length+k.val+1 ≤ n → (k.val ≤ P.length ∨ longLaw h) →
      ∀ t ∉ bad, |historyIncrement P h k.val t| ≤
        Real.exp (w/2+historyIncrementExponent (d h) (ν h) P.length k.val) := by
  let B := (4/3)*(40*(K/4)^2*(128/3+1/(normShift b-normShift a))*endpointEnergyConstant)
  let L (j : Fin alphabet) := Real.exp (tiltDecay (symbol j)+ν (symbol j))
  let C := B*∑ j, L j
  have hAB : 0 < normShift b-normShift a := by
    have he (s : ℝ) : normShift s = 3*(s/(1+s)) := by unfold normShift; ring
    rw [he,he]
    have hh := (compact_slope_endpoints ha hab hb).2.1
    linarith
  have hB : 0 ≤ B := by have := endpointEnergyConstant_pos; dsimp [B]; positivity
  have hL (j : Fin alphabet) : 0 ≤ L j := (Real.exp_pos _).le
  have hC : 0 ≤ C := mul_nonneg hB (Finset.sum_nonneg (fun j _ => hL j))
  refine ⟨C,hC,historyIncrement_simultaneous_exception ha hab.le hb symbol d ν longLaw hC (w:=w) ?_⟩
  intro p j k P h hlen hlegal
  have hh := endpoint_square_slope P h k.val ha hab hb hK (hν j) hstrip (hMass p j k hlen hlegal)
  refine hh.trans ?_
  have hCoef : B*L j ≤ C := by
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ j)) hB
  exact mul_le_mul hCoef (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (historyIncrementExponent_antitone (ν:=ν h) (hd j) P.length k.val) (by norm_num)))
    (Real.exp_pos _).le hC

end Favard.TiltedPositiveAngular
