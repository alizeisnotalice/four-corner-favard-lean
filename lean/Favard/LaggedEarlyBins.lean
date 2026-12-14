import Favard.LaggedRunLaw
import Favard.LaggedSquareSlope

/-! The early-history set remains small after saturation by short angular bins. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem laggedAngle_mul (t : ℝ) : 3*laggedAngle t = laggedU t := (laggedU_eq_angle t).symm

abbrev laggedBinRateFactor : ℝ := 73*laggedLowerCap

theorem laggedBinRateFactor_one_le : 1 ≤ laggedBinRateFactor := by norm_num

theorem laggedRunD_compare_smallAngle (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192)
    {t u : ℝ} (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hu : u ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hd : |laggedAngle t-laggedAngle u| ≤ 1/((4:ℝ)^P.length*2048)) :
    laggedRunD P t ≤ laggedBinRateFactor*laggedRunD P u := by
  let B : Set ℝ := {laggedAngle t,laggedAngle u}
  have hwall (v) (hv : v ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
      3*laggedAngle v ∈ Icc (13821/18432:ℝ) (13827/18432) := by
    rw [laggedAngle_mul]
    exact laggedU_mem_walls hv
  have hB (z) (hz : z ∈ B) : 3*z ∈ Icc (13821/18432:ℝ) (13827/18432) := by
    rcases (show z = laggedAngle t ∨ z = laggedAngle u by simpa [B] using hz) with rfl | rfl
    · exact hwall t ht
    · exact hwall u hu
  have hbin (z) (hz : z ∈ B) : |z-laggedAngle u| ≤ 1/((4:ℝ)^P.length*2048) := by
    rcases (show z = laggedAngle t ∨ z = laggedAngle u by simpa [B] using hz) with rfl | rfl
    · exact hd
    · simp
  have h₁ := laggedTent_le_active B P (show laggedAngle t ∈ B by simp [B])
  have h₂ := laggedActive_flatLower_le (hwall u hu) hB P hP hbin
  have h₃ := (laggedTent_flatLower_compare (hwall u hu) P hP).2
  simpa only [laggedAngle_mul,laggedRunD,mul_assoc] using h₁.trans (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 73)))

private theorem laggedRate_compare_smallAngle (n : ℕ) {t u : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hu : u ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hd : |laggedAngle t-laggedAngle u| ≤ 1/((4:ℝ)^n*2048)) :
    laggedRate n (laggedU t) ≤ laggedBinRateFactor*laggedRate n (laggedU u) := by
  have h := laggedRunD_compare_smallAngle (List.replicate n (192:ℝ))
    (fun h hh => by rw [List.eq_of_mem_replicate hh]; norm_num) ht hu
    (by simpa only [List.length_replicate] using hd)
  simpa only [laggedRunD,laggedMixedTest_independent] using h

private theorem laggedHistory_floor (n : ℕ) (U : ℝ) : 1 ≤ laggedHistory n U := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem laggedHistory_compare_smallAngle (n : ℕ) {t u : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hu : u ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hd : |laggedAngle t-laggedAngle u| ≤ 1/((4:ℝ)^n*2048)) :
    laggedHistory n (laggedU t) ≤ laggedBinRateFactor*laggedHistory n (laggedU u) := by
  have hK : 0 ≤ laggedBinRateFactor := zero_le_one.trans laggedBinRateFactor_one_le
  have hD := laggedRate_compare_smallAngle n ht hu hd
  induction n with
  | zero =>
    unfold laggedHistory
    apply max_le
    · have h := le_max_left (1:ℝ) (laggedRate 0 (laggedU u))
      exact h.trans (le_mul_of_one_le_left (zero_le_one.trans h) laggedBinRateFactor_one_le)
    · exact hD.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
  | succ n ih =>
    have hprev : |laggedAngle t-laggedAngle u| ≤ 1/((4:ℝ)^n*2048) :=
      hd.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by norm_num)))
    unfold laggedHistory
    exact max_le ((ih hprev (laggedRate_compare_smallAngle _ ht hu hprev)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK))
      (hD.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK))

theorem laggedT_compare_smallAngle (n : ℕ) {t u : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hu : u ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hd : |laggedAngle t-laggedAngle u| ≤ 1/((4:ℝ)^n*2048)) :
    laggedT n (laggedU t) ≤ laggedBinRateFactor^2*laggedT n (laggedU u) := by
  have hDt := laggedRate_pos_first_gap n ht
  have hDu := laggedRate_pos_first_gap n hu
  have hD := laggedRate_compare_smallAngle n hu ht (by simpa only [abs_sub_comm] using hd)
  have hH := laggedHistory_compare_smallAngle n ht hu hd
  have hn : 0 ≤ laggedHistory n (laggedU u) := zero_le_one.trans (laggedHistory_floor _ _)
  unfold laggedT
  rw [← mul_div_assoc,div_le_div_iff₀ hDt hDu]
  exact (mul_le_mul hH hD hDu.le (by positivity)).trans_eq (by ring)

def laggedEarlyPrefix (n : ℕ) (w : ℝ) : ℕ := min n ⌈laggedHistoryBeta*w⌉₊

def laggedEarlyEvent (n : ℕ) (w : ℝ) (s : ℕ) : Set ℝ :=
  {t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight |
    s = 0 ∨ laggedHistoryThreshold w s < laggedT (laggedEarlyPrefix n w) (laggedU t)}

open Classical in
/-- The union of all bins that meet the early-history event. -/
def laggedBinSaturation {ι : Type*} (bins : ι → Set ℝ) (E : Set ℝ) : Set ℝ :=
  ⋃ i, if (bins i ∩ E).Nonempty then bins i else ∅

theorem laggedEarlyEvent_subset_saturation {ι : Type*} (bins : ι → Set ℝ) (n : ℕ) (w : ℝ) (s : ℕ)
    (hcover : Ioc laggedFirstGapLeft laggedFirstGapRight ⊆ ⋃ i, bins i) :
    laggedEarlyEvent n w s ⊆ laggedBinSaturation bins (laggedEarlyEvent n w s) := by
  classical
  intro t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ht.1)
  exact mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left (show (bins i ∩ laggedEarlyEvent n w s).Nonempty from ⟨t,hi,ht⟩)] using hi⟩

theorem laggedBinSaturation_measurable {ι : Type*} [Countable ι] (bins : ι → Set ℝ) (E : Set ℝ)
    (hb : ∀ i, MeasurableSet (bins i)) : MeasurableSet (laggedBinSaturation bins E) := by
  classical
  exact MeasurableSet.iUnion fun i => by split_ifs; exacts [hb i,by simp]

abbrev laggedEarlyThresholdFactor : ℝ := 128*laggedBinRateFactor^2

private theorem laggedEarly_bin_subset {ι : Type*} (bins : ι → Set ℝ) (n : ℕ) (w : ℝ) {s : ℕ}
    (hs : s ≠ 0) (hB : ∀ i, bins i ⊆ Ioc laggedFirstGapLeft laggedFirstGapRight)
    (hmesh : ∀ i, ∀ t ∈ bins i, ∀ u ∈ bins i, |laggedAngle t-laggedAngle u| ≤
      1/((4:ℝ)^(laggedEarlyPrefix n w)*2048)) :
    laggedBinSaturation bins (laggedEarlyEvent n w s) ⊆
      {t | laggedHistoryThreshold w s/laggedEarlyThresholdFactor < exteriorT (laggedEarlyPrefix n w+1) t} := by
  classical
  intro t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  by_cases hex : (bins i ∩ laggedEarlyEvent n w s).Nonempty
  · have ht' : t ∈ bins i := by simpa only [ite_eq_left hex] using hi
    obtain ⟨u,hu,hu'⟩ := hex
    have hactive := hu'.2.resolve_left hs
    have htJ := Ioc_subset_Icc_self (hB i ht')
    have huJ := Ioc_subset_Icc_self (hB i hu)
    have hT := laggedT_compare_smallAngle (laggedEarlyPrefix n w) huJ htJ (hmesh i u hu t ht')
    have horig := (exteriorT_compare_laggedT (laggedEarlyPrefix n w) htJ).2
    apply (div_lt_iff₀ (by positivity : 0 < laggedEarlyThresholdFactor)).mpr
    change laggedHistoryThreshold w s < exteriorT (laggedEarlyPrefix n w+1) t*laggedEarlyThresholdFactor
    rw [mul_comm (exteriorT (laggedEarlyPrefix n w+1) t)]
    exact hactive.trans_le (hT.trans ((mul_le_mul_of_nonneg_left horig (by positivity)).trans_eq (by
      rw [← mul_assoc,mul_comm (laggedBinRateFactor^2) (128:ℝ)])))
  · simp [hex] at hi

/-- A fifth moment on the original rates controls the saturated early event.
The factor outside the polynomial is independent of the depth and the layer. -/
theorem laggedEarly_bin_measure {ι : Type*} (bins : ι → Set ℝ) (n : ℕ) {w : ℝ} (hw : 0 < w)
    (s : ℕ) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      C*((j:ℝ)+1)^d*laggedHistoryRho^j)
    (hB : ∀ i, bins i ⊆ Ioc laggedFirstGapLeft laggedFirstGapRight)
    (hmesh : ∀ i, ∀ t ∈ bins i, ∀ u ∈ bins i, |laggedAngle t-laggedAngle u| ≤
      1/((4:ℝ)^(laggedEarlyPrefix n w)*2048)) :
    (volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)).real
      (laggedBinSaturation bins (laggedEarlyEvent n w s)) ≤
      (C*laggedHistoryRho^2*laggedEarlyThresholdFactor^5 + (laggedFirstGapRight-laggedFirstGapLeft))*
        ((n:ℝ)+2)^d*Real.exp (-((s:ℝ)/1000000)*w) := by
  let a := laggedFirstGapLeft
  let b := laggedFirstGapRight
  let μ := volume.restrict (Ioc a b)
  let A := laggedEarlyThresholdFactor
  let ρ := laggedHistoryRho
  let P := ((n:ℝ)+2)^d
  let j := laggedEarlyPrefix n w+1
  have ha : 1/2 < a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a,b]
  have hb : b ≤ 1 := by norm_num [b]
  have hA : 0 < A := by dsimp [A]; positivity
  have hρ : 0 < ρ := by norm_num [ρ]
  have hP : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ (n:ℝ)+2)
  by_cases hs : s = 0
  · subst s
    have hμ : μ.real univ = b-a := by simp [μ, Real.volume_real_Ioc_of_le hab]
    have h := (measureReal_mono (μ:=μ) (subset_univ (laggedBinSaturation bins (laggedEarlyEvent n w 0)))).trans_eq hμ
    refine h.trans ?_
    change b-a ≤ (C*ρ^2*A^5+(b-a))*P*Real.exp (-((↑(0:ℕ):ℝ)/1000000)*w)
    simp only [Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.exp_zero,mul_one]
    have hC' : 0 ≤ C*ρ^2*A^5 := by positivity
    exact (le_add_of_nonneg_left hC').trans
      (le_mul_of_one_le_right (add_nonneg hC' (sub_nonneg.mpr hab)) hP)
  have hjn : j ≤ n+1 := Nat.succ_le_succ (min_le_left _ _)
  have hj' : (j:ℝ) ≤ laggedHistoryBeta*w+2 := by
    have hmin : ((laggedEarlyPrefix n w:ℕ):ℝ) ≤ (⌈laggedHistoryBeta*w⌉₊:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ laggedHistoryBeta*w by positivity)
    dsimp [j]; push_cast; linarith only [hmin,hceil]
  have hf : (∫ t in Ioc a b, exteriorT j t^5) ≤ (C*P)*ρ^j := by
    have hpoly : ((j:ℝ)+1)^d ≤ P := by
      have hjc : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hjn
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hjc]) _
    exact (hfifth j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC) (by positivity))
  let β := laggedHistoryBeta+1/w
  let σ := (s:ℝ)/1000000-(Real.log ρ+5*Real.log A)/w
  have hβ : β*w = laggedHistoryBeta*w+1 := by dsimp [β]; field_simp
  have hσ : σ*w = ((s:ℝ)/1000000)*w-Real.log ρ-5*Real.log A := by dsimp [σ]; field_simp; ring
  have htheta : laggedHistoryThreshold w s / A = Real.exp ((σ+β*Real.log ρ)*w/5) := by
    rw [laggedHistoryThreshold, ← Real.exp_log hA, ← Real.exp_sub]
    congr 1
    change (((s:ℝ)/1000000+laggedHistoryBeta*Real.log ρ)*w)/5-Real.log A = _
    linear_combination -(hσ + Real.log ρ*hβ)/5
  have hj'' : (j:ℝ) ≤ β*w+1 := by linarith only [hβ,hj']
  have hM := balancedHistory_fifth_markov (s:=σ) ha hab hb (mul_nonneg hC (zero_le_one.trans hP))
    (show 1 ≤ ρ by norm_num [ρ]) hj'' hf
  have hset := laggedEarly_bin_subset bins n w hs hB hmesh
  change μ.real _ ≤ (C*ρ^2*A^5+(b-a))*P*Real.exp (-((s:ℝ)/1000000)*w)
  refine (measureReal_mono hset).trans ?_
  change μ.real {t | laggedHistoryThreshold w s/A < exteriorT j t} ≤ _
  rw [htheta]
  apply hM.trans
  rw [show -σ*w = Real.log ρ+5*Real.log A + -((s:ℝ)/1000000)*w by linarith only [hσ],
    Real.exp_add,Real.exp_add,Real.exp_log hρ, show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hA]
  have hV := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (zero_le_one.trans hP))
    (Real.exp_pos (-((s:ℝ)/1000000)*w)).le
  nlinarith only [hV]

end Favard
