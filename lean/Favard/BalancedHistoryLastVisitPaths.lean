import Favard.BalancedHistoryLastVisit
import Favard.TiltedPositiveAngularPaths

/-! Every active word contributes to an interior-prefix class with at most two
possible extremal tails after its first free digit. -/
noncomputable section
open Set Classical
namespace Favard.TiltedPositiveAngular
open Favard.TiltedPositive Favard.BalancedSchedule

private theorem forced_positive_tail {U x : ℝ} (hU : U ∈ strip)
    (hx : 3/4 < x) {d : List PairDigit} (hend : |follow U d x| < 1)
    (hvis : ∀ k ≤ d.length, 3/4 < |follow U (d.take k) x|) :
    d = List.replicate d.length (0,0) := by
  induction d generalizing x with
  | nil => rfl
  | cons e d ih =>
    have hu : U ∈ Icc (1:ℝ) 2 := ⟨by linarith [hU.1],by linarith [hU.2]⟩
    let y := 4*x+pairShift U e
    have hy : |y| < 1 := follow_preserves_exterior hU d hend
    obtain ⟨he₁,he₂,hyp⟩ := active_positive_extreme hu hx e.1 e.2 hy
    have he : e = (0,0) := Prod.ext he₁ he₂
    have hvis' (k : ℕ) (hk : k ≤ d.length) : 3/4 < |follow U (d.take k) y| := by
      simpa only [List.take_succ_cons,follow,y] using hvis (k+1) (by simpa using hk)
    have hy' : 3/4 < y := by
      have hm := hvis' 0 (Nat.zero_le _)
      have hy₀ : 0 < y := hyp.1
      simpa only [List.take_zero,follow,abs_of_pos hy₀] using hm
    simp only [List.length_cons,List.replicate_succ,he]
    exact congrArg (List.cons (0,0)) (ih hy' hend hvis')

private theorem forced_negative_tail {U x : ℝ} (hU : U ∈ strip)
    (hx : x < -3/4) {d : List PairDigit} (hend : |follow U d x| < 1)
    (hvis : ∀ k ≤ d.length, 3/4 < |follow U (d.take k) x|) :
    d = List.replicate d.length (2,2) := by
  induction d generalizing x with
  | nil => rfl
  | cons e d ih =>
    have hu : U ∈ Icc (1:ℝ) 2 := ⟨by linarith [hU.1],by linarith [hU.2]⟩
    let y := 4*x+pairShift U e
    have hy : |y| < 1 := follow_preserves_exterior hU d hend
    obtain ⟨he₁,he₂,hyn⟩ := active_negative_extreme hu hx e.1 e.2 hy
    have he : e = (2,2) := Prod.ext he₁ he₂
    have hvis' (k : ℕ) (hk : k ≤ d.length) : 3/4 < |follow U (d.take k) y| := by
      simpa only [List.take_succ_cons,follow,y] using hvis (k+1) (by simpa using hk)
    have hy' : y < -3/4 := by
      have hm := hvis' 0 (Nat.zero_le _)
      have hy₀ : y < 0 := hyn.2
      simp only [List.take_zero,follow,abs_of_neg hy₀] at hm
      linarith only [hm]
    simp only [List.length_cons,List.replicate_succ,he]
    exact congrArg (List.cons (2,2)) (ih hy' hend hvis')

private theorem balanced_follow_sub_le (d : List PairDigit) (U V x y : ℝ) :
    |follow U d x-follow V d y| ≤
      (4:ℝ)^d.length*|x-y|+(2/3)*((4:ℝ)^d.length-1)*|U-V| := by
  induction d generalizing x y with
  | nil => simp [follow]
  | cons e d ih =>
    have hs : |transferStep e.1-transferStep e.2| ≤ 2 := by
      rcases e with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [transferStep]
    have hstep : |(4*x+pairShift U e)-(4*y+pairShift V e)| ≤ 4*|x-y|+2*|U-V| := by
      rw [show (4*x+pairShift U e)-(4*y+pairShift V e) =
        4*(x-y)+(transferStep e.1-transferStep e.2)*(U-V) by unfold pairShift; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    simp only [follow,List.length_cons,pow_succ]
    refine (ih _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (4:ℝ)^d.length by positivity)
    linarith only [hh]

/-- In the manuscript coordinate `U = 3z`, the Lipschitz constant
for a word of length `j` is bounded by `(8/3) · 4^j`. -/
theorem balanced_state_lipschitz (d : List PairDigit) (U V : ℝ) :
    |state d U-state d V| ≤ (8/3)*(4:ℝ)^d.length*|U-V| := by
  have h := balanced_follow_sub_le d U V (3-2*U) (3-2*V)
  rw [show (3-2*U)-(3-2*V) = -(2:ℝ)*(U-V) by ring,abs_mul,
    abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.trans (by linarith only [abs_nonneg (U-V)])

def lastVisitEvent (U : ℝ) (d : List PairDigit) (j : ℕ) : Prop :=
  |state (d.take j) U| ≤ 13/16 ∧
    (d.drop (j+1) = List.replicate (d.length-(j+1)) (0,0) ∨
      d.drop (j+1) = List.replicate (d.length-(j+1)) (2,2))

/-- The active path has such a last-visit witness at each parameter in its bin. -/
theorem active_lastVisit {S : Set ℝ} {d : List PairDigit} {U : ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S) (hact : active S d)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^d.length)) :
    ∃ j ≤ d.length, lastVisitEvent U d j := by
  obtain ⟨v,hv,hact⟩ := hact
  let Seen (j : ℕ) : Prop := |state (d.take j) v| ≤ 3/4
  let j := Nat.findGreatest Seen d.length
  have hj : j ≤ d.length := Nat.findGreatest_le _
  have hstart : Seen 0 := by
    change |3-2*v| ≤ 3/4
    apply abs_le.mpr
    constructor <;> linarith [((hS hv).1),((hS hv).2)]
  have hvis : Seen j := Nat.findGreatest_spec (Nat.zero_le _) hstart
  have hlater (k : ℕ) (hjk : j < k) (hkd : k ≤ d.length) :
      3/4 < |state (d.take k) v| := lt_of_not_ge (Nat.findGreatest_is_greatest hjk hkd)
  have hnow : |state (d.take j) U| ≤ 13/16 := by
    have hLip := balanced_state_lipschitz (d.take j) U v
    have hpow : (4:ℝ)^(d.take j).length ≤ (4:ℝ)^d.length :=
      pow_le_pow_right₀ (by norm_num) (by simp [List.length_take])
    have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤8/3))
      (abs_nonneg (U-v))).trans (mul_le_mul_of_nonneg_left (hdiam U hU v hv) (by positivity))
    have h₁' : |state (d.take j) U-state (d.take j) v| ≤ 1/16 := by
      apply hLip.trans (h₁.trans_eq _)
      field_simp; norm_num
    have h₂ := (abs_add_le (state (d.take j) U-state (d.take j) v) (state (d.take j) v)).trans
      (add_le_add h₁' hvis)
    rw [sub_add_cancel] at h₂
    linarith only [h₂]
  refine ⟨j,hj,hnow,?_⟩
  by_cases hj' : j+1 ≤ d.length
  · let R := d.drop (j+1)
    let x := state (d.take (j+1)) v
    have hlen : R.length = d.length-(j+1) := List.length_drop
    have hOuter : 3/4 < |x| := hlater _ (by omega) hj'
    have hend : |follow v R x| < 1 := by
      have he := follow_append v (d.take (j+1)) (d.drop (j+1)) (3-2*v)
      rw [List.take_append_drop] at he
      exact he ▸ hact
    have htail (k : ℕ) (hk : k ≤ R.length) : 3/4 < |follow v (R.take k) x| := by
      have hsplit :
          d.take (j+1) ++ R.take k = d.take (j+1+k) := by
        have he := List.take_append_drop (j+1) (d.take (j+1+k))
        rw [List.take_take,Nat.min_eq_left (by omega),← List.take_drop] at he
        exact he
      have hp := hlater (j+1+k) (by omega) (by omega)
      rw [← hsplit,state,follow_append] at hp
      exact hp
    rcases le_total 0 x with hx | hx
    · refine Or.inl ?_
      rw [← hlen]
      exact forced_positive_tail (hS hv) (by simpa only [abs_of_nonneg hx] using hOuter) hend htail
    · refine Or.inr ?_
      rw [← hlen]
      have hx' : x < -3/4 := by
        rw [abs_of_nonpos hx] at hOuter
        linarith only [hOuter]
      exact forced_negative_tail (hS hv) hx' hend htail
  · exact Or.inl (by simp [List.drop_eq_nil_of_le (by omega : d.length ≤ j+1),
      Nat.sub_eq_zero_of_le (by omega : d.length ≤ j+1)])

end Favard.TiltedPositiveAngular
