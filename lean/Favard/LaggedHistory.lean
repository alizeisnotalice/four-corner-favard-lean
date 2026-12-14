import Favard.BalancedHistoryLayers

/-! The six-layer first-gap schedule. The finite terminal table supplies the
threshold cost. The lower-run estimate is a separate analytic input. -/

noncomputable section
open Set MeasureTheory Finset
namespace Favard

abbrev laggedHistoryRho : ℝ := 23/10
abbrev laggedHistoryBeta : ℝ := 6/5

/-- Mesh endpoints of the six layers at archive tag 6912, in millionths. -/
def laggedHistoryLeft (i : Fin 6) : ℕ := ![0,194622,336412,457802,588747,760973] i
def laggedHistoryRight (i : Fin 6) : ℕ := ![194622,336412,457802,588747,760973,1000000] i

/-- The stage-192 long cost, in billionths. -/
def laggedHistoryLong (i : Fin 6) : ℕ :=
  ![760178334,731820302,707542282,681353340,646908165,584437278] i

def laggedHistoryThreshold (w : ℝ) (s : ℕ) : ℝ :=
  Real.exp (((s:ℝ)/1000000+laggedHistoryBeta*Real.log laggedHistoryRho)*w/5)

/-- In the original coordinates the reindexing consumes one extra digit. -/
def laggedHistoryPrefix (n : ℕ) (w : ℝ) : ℕ := min n (⌈laggedHistoryBeta*w⌉₊+1)

theorem laggedHistoryPrefix_succ (n : ℕ) (w : ℝ) :
    laggedHistoryPrefix (n+1) w = min n ⌈laggedHistoryBeta*w⌉₊+1 := by
  unfold laggedHistoryPrefix
  omega

theorem laggedHistory_log_bound : Real.log laggedHistoryRho ≤ (832909123:ℝ)/1000000000 := by
  let x : ℚ := 832909123/1000000000
  have hcert : (23/10:ℚ) ≤ ∑ k ∈ range 18, x^k / k.factorial := by
    decide +kernel
  have hr : (23/10:ℝ) ≤ ∑ k ∈ range 18, (x:ℝ)^k / k.factorial := by
    have hc : ((↑(23/10:ℚ)):ℝ) ≤ (↑(∑ k ∈ range 18, x^k / k.factorial):ℝ) :=
      Rat.cast_le.mpr hcert
    push_cast at hc
    exact hc
  have hx : (0:ℝ) ≤ (x:ℝ) := by norm_num [x]
  apply (Real.log_le_iff_le_exp (by norm_num : 0 < laggedHistoryRho)).mpr
  simpa [x] using hr.trans (Real.sum_le_exp_of_nonneg hx 18)

theorem laggedHistory_terminal_cost (i : Fin 6) :
    (laggedHistoryLong i:ℝ)/1000000000 +
      ((laggedHistoryRight i:ℝ)/1000000+laggedHistoryBeta*Real.log laggedHistoryRho)/5 ≤
      (999000956:ℝ)/1000000000 := by
  have hlog := laggedHistory_log_bound
  fin_cases i <;> norm_num [laggedHistoryLong,laggedHistoryRight] <;> linarith only [hlog]

theorem laggedHistory_locate (f : ℕ → ℝ) {T : ℝ} (h : T ≤ f 1000000) :
    ∃ i : Fin 6, (laggedHistoryLeft i = 0 ∨ f (laggedHistoryLeft i) < T) ∧
      T ≤ f (laggedHistoryRight i) := by
  by_cases h₀ : T ≤ f 194622
  · exact ⟨0,Or.inl rfl,h₀⟩
  by_cases h₁ : T ≤ f 336412
  · exact ⟨1,Or.inr (lt_of_not_ge h₀),h₁⟩
  by_cases h₂ : T ≤ f 457802
  · exact ⟨2,Or.inr (lt_of_not_ge h₁),h₂⟩
  by_cases h₃ : T ≤ f 588747
  · exact ⟨3,Or.inr (lt_of_not_ge h₂),h₃⟩
  by_cases h₄ : T ≤ f 760973
  · exact ⟨4,Or.inr (lt_of_not_ge h₃),h₄⟩
  · exact ⟨5,Or.inr (lt_of_not_ge h₄),h⟩

/-- Lower-run estimate after the mixed-law induction and comparison with the original rates.
The sections are taken in the delayed history parameter `F` with original depth indexing. -/
def laggedHistoryRestartInput (a b B C W : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (w : ℝ), W ≤ w → ∃ bad : Fin 6 → Set ℝ,
    (∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ C*((n:ℝ)+1)^d*Real.exp (-w)) ∧
    ∀ (i : Fin 6) (t : ℝ), t ∈ Ioc a b → t ∉ bad i →
      (laggedHistoryLeft i = 0 ∨
        laggedHistoryThreshold w (laggedHistoryLeft i) < F (laggedHistoryPrefix n w) t) →
      F (laggedHistoryPrefix n w) t ≤ laggedHistoryThreshold w (laggedHistoryRight i) →
      ∀ k ∈ Finset.Icc (laggedHistoryPrefix n w) n,
        exteriorQ k n t ≤ B*Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w)

private theorem laggedHistory_high {a b A C w : ℝ} {j : ℕ} {F : ℝ → ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hw : 0 < w) (hj : (j:ℝ) ≤ laggedHistoryBeta*w+2)
    (hF : ∀ t ∈ Ioc a b, F t ≤ A*exteriorT j t)
    (hfifth : (∫ t in Ioc a b, exteriorT j t^5) ≤ C*laggedHistoryRho^j) :
    (volume.restrict (Ioc a b)).real {t | laggedHistoryThreshold w 1000000 < F t} ≤
      C*laggedHistoryRho^2*A^5*Real.exp (-w) := by
  let rho := laggedHistoryRho
  let b' := laggedHistoryBeta+1/w
  let s' := 1-(Real.log rho+5*Real.log A)/w
  let μ := volume.restrict (Ioc a b)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hrho : 1 ≤ rho := by norm_num [rho]
  have hρ : 0 < rho := zero_lt_one.trans_le hrho
  have hβ : b'*w = laggedHistoryBeta*w+1 := by
    dsimp [b']; field_simp
  have hs : s'*w = w-Real.log rho-5*Real.log A := by
    dsimp [s']; field_simp; ring
  have hthreshold : laggedHistoryThreshold w 1000000 / A =
      Real.exp ((s'+b'*Real.log rho)*w/5) := by
    rw [laggedHistoryThreshold, ← Real.exp_log hA₀, ← Real.exp_sub]
    congr 1
    norm_num only [Nat.cast_ofNat, div_self (by norm_num : (1000000:ℝ) ≠ 0)]
    change (1+laggedHistoryBeta*Real.log rho)*w/5-Real.log A = _
    linear_combination -(hs + Real.log rho*hβ)/5
  have hfactor : C*rho*Real.exp (-s'*w) = C*rho^2*A^5*Real.exp (-w) := by
    rw [show -s'*w = Real.log rho+5*Real.log A + -w by linarith only [hs]]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hρ,
      show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hA₀]
    ring
  let high := {t | laggedHistoryThreshold w 1000000 < F t}
  change μ.real high ≤ _
  have hrestr : μ.real high = μ.real (high ∩ Ioc a b) := by
    simp only [μ,measureReal_restrict_apply' measurableSet_Ioc,Set.inter_assoc,Set.inter_self]
  rw [hrestr]
  have hsub : high ∩ Ioc a b ⊆ {t | Real.exp ((s'+b'*Real.log rho)*w/5) < exteriorT j t} := by
    intro t ht
    change Real.exp _ < exteriorT j t
    rw [← hthreshold, div_lt_iff₀ hA₀]
    exact ht.1.trans_le (by simpa [mul_comm] using hF t ht.2)
  have hj' : (j:ℝ) ≤ b'*w+1 := by linarith only [hβ,hj]
  exact (measureReal_mono hsub).trans ((balancedHistory_fifth_markov (s:=s') ha hab hb hC hrho
    hj' hfifth).trans_eq hfactor)

private theorem laggedHistory_tail_large {a b A B C W : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hcmp : ∀ j t, t ∈ Ioc a b → exteriorT j t ≤ A*F j t ∧ F j t ≤ A*exteriorT j t)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc a b, exteriorT j t^5) ≤ C*((j:ℝ)+1)^d*laggedHistoryRho^j)
    (hR : laggedHistoryRestartInput a b B C W d F) (n : ℕ) (w : ℝ) (hw : 0 < w) (hW : W ≤ w) :
    (volume.restrict (Ioc a b)).real {t | A*B*Real.exp (balancedHistoryM*w) < exteriorT n t} ≤
      (C*laggedHistoryRho^2*A^5+6*C)*((n:ℝ)+1)^d*Real.exp (-w) := by
  let μ := volume.restrict (Ioc a b)
  let j := laggedHistoryPrefix n w
  let P := ((n:ℝ)+1)^d
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hjn : j ≤ n := min_le_left _ _
  have hj : (j:ℝ) ≤ laggedHistoryBeta*w+2 := by
    have h₁ : (j:ℝ) ≤ ((⌈laggedHistoryBeta*w⌉₊+1:ℕ):ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h₂ := Nat.ceil_lt_add_one (show 0 ≤ laggedHistoryBeta*w by positivity)
    push_cast at h₁
    linarith only [h₁,h₂]
  have hpoly : ((j:ℝ)+1)^d ≤ P := by dsimp [P]; gcongr
  let high := {t | laggedHistoryThreshold w 1000000 < F j t}
  have hhigh : μ.real high ≤ C*P*laggedHistoryRho^2*A^5*Real.exp (-w) :=
    laggedHistory_high ha hab hb hA (mul_nonneg hC hP) hw hj (fun t ht => (hcmp j t ht).2)
      ((hfifth j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC) (by positivity)))
  obtain ⟨bad,hbad,hr⟩ := hR n w hW
  let tail := {t | A*B*Real.exp (balancedHistoryM*w) < exteriorT n t}
  have hsub : tail ∩ Ioc a b ⊆ high ∪ ⋃ i, bad i := by
    intro t ht
    by_contra hg
    obtain ⟨i,hlo,hhi⟩ := laggedHistory_locate (laggedHistoryThreshold w)
      (show F j t ≤ laggedHistoryThreshold w 1000000 from le_of_not_gt (fun h => hg (Or.inl h)))
    have hbad' : t ∉ bad i := fun h => hg (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have hth : 1 ≤ laggedHistoryThreshold w (laggedHistoryRight i) := by
      apply Real.one_le_exp
      exact div_nonneg (mul_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))) hw.le) (by norm_num)
    have hA' : 1 ≤ A*laggedHistoryThreshold w (laggedHistoryRight i) := by
      nlinarith only [hth,hA,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hth)]
    have hB' : 0 ≤ B*Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w) := by positivity
    have hfinal := balancedHistory_restart hjn (ha.trans ht.2.1) (ht.2.2.trans hb) hA' hB'
      ((hcmp j t ht.2).1.trans (mul_le_mul_of_nonneg_left hhi (by positivity)))
      (hr i t ht.2 hbad' hlo hhi)
    have hM : (999000956:ℝ)/1000000000 ≤ balancedHistoryM := by norm_num [balancedHistoryM]
    have hc := (laggedHistory_terminal_cost i).trans hM
    have hc' := mul_le_mul_of_nonneg_right hc hw.le
    apply (show A*B*Real.exp (balancedHistoryM*w) < exteriorT n t from ht.1).not_ge
    apply hfinal.trans
    rw [show (A*laggedHistoryThreshold w (laggedHistoryRight i)) *
        (B*Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w)) = A*B *
          (laggedHistoryThreshold w (laggedHistoryRight i)*
            Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [laggedHistoryThreshold,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hc']
  have he : μ.real tail = μ.real (tail ∩ Ioc a b) := by
    simp only [μ,measureReal_restrict_apply' measurableSet_Ioc,Set.inter_assoc,Set.inter_self]
  calc
    μ.real tail = μ.real (tail ∩ Ioc a b) := he
    _ ≤ μ.real (high ∪ ⋃ i, bad i) := measureReal_mono hsub
    _ ≤ μ.real high + μ.real (⋃ i, bad i) := measureReal_union_le _ _
    _ ≤ C*P*laggedHistoryRho^2*A^5*Real.exp (-w)+∑ i : Fin 6, C*P*Real.exp (-w) :=
      add_le_add hhigh ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ => hbad i)))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The first-gap analytic conversion with its three inputs isolated:
comparison of histories, the fifth moment, and the lower runs. -/
theorem laggedHistory_moment_of_restarts {a b A B C W : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hcmp : ∀ j t, t ∈ Ioc a b → exteriorT j t ≤ A*F j t ∧ F j t ≤ A*exteriorT j t)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc a b, exteriorT j t^5) ≤ C*((j:ℝ)+1)^d*laggedHistoryRho^j)
    (hR : laggedHistoryRestartInput a b B C W d F) : delayedHistoryMomentInput a b := by
  apply balancedHistory_moment_of_tail ha hab hb
  let μ := volume.restrict (Ioc a b)
  let V := μ.real univ
  let D := C*laggedHistoryRho^2*A^5+6*C
  let L := Real.log (A*B)/balancedHistoryM
  let R := max W 1+L
  have hLp : 0 < balancedHistoryM := by norm_num [balancedHistoryM]
  have hAB : 0 < A*B := by positivity
  have hL : balancedHistoryM*L = Real.log (A*B) := by
    dsimp [L]; field_simp
  have hV : 0 ≤ V := measureReal_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*Real.exp L + V*Real.exp R,by positivity,d,?_⟩
  intro n w hw
  let P := ((n:ℝ)+1)^d
  have hP : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ (n:ℝ)+1)
  by_cases hR' : R ≤ w
  · have hw' : W ≤ w-L := by dsimp [R] at hR'; linarith [le_max_left W (1:ℝ)]
    have hw₀ : 0 < w-L := by dsimp [R] at hR'; linarith [le_max_right W (1:ℝ)]
    have h := laggedHistory_tail_large ha hab hb hA hB hC hcmp hfifth hR n (w-L) hw₀ hw'
    have he : A*B*Real.exp (balancedHistoryM*(w-L)) = Real.exp (balancedHistoryM*w) := by
      rw [← Real.exp_log hAB,← Real.exp_add]
      congr 1
      linarith only [hL]
    rw [he,show -(w-L) = L + -w by ring, Real.exp_add] at h
    refine h.trans ?_
    change D*P*(Real.exp L*Real.exp (-w)) ≤ (D*Real.exp L+V*Real.exp R)*P*Real.exp (-w)
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hV (Real.exp_pos R).le)
      (zero_le_one.trans hP)) (Real.exp_pos (-w)).le]
  · refine (measureReal_mono (s₂:=univ) (subset_univ _) : _ ≤ V).trans ?_
    have hV' : V ≤ V*Real.exp R*Real.exp (-w) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hV (Real.one_le_exp (by linarith [lt_of_not_ge hR']))
    apply hV'.trans
    change V*Real.exp R*Real.exp (-w) ≤ (D*Real.exp L+V*Real.exp R)*P*Real.exp (-w)
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (mul_nonneg hD (Real.exp_pos L).le)).trans
      (le_mul_of_one_le_right (by positivity) hP)) (Real.exp_pos _).le

end Favard
