import Favard.NearShellLawVerified

/-! Passing from the dyadic normalized L1 estimates to the real-valued
shell widths in the original local coefficient statement. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

private theorem nearShell_radius_double (k : ℕ) : 2*radius (k+1)=radius k := by
  unfold radius
  rw [pow_succ _ (k+1)]
  ring

private theorem nearShell_enclosing_dyadic {a : ℝ} (ha : 0 < a) (hs : a ≤ 1/8) :
    ∃ k : ℕ, radius (k+2) ≤ a ∧ a ≤ 2*radius (k+2) := by
  classical
  have hpow : Tendsto (fun k : ℕ => radius (k+2)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).mul_const ((1/2:ℝ)^3)
    rw [zero_mul] at hp
    exact hp.congr (fun k => by unfold radius; rw [show k+2+1 = k+3 by omega, pow_add])
  have h : ∃ k : ℕ, radius (k+2) ≤ a := (hpow.eventually_le_const ha).exists
  let k := Nat.find h
  refine ⟨k,Nat.find_spec h,?_⟩
  by_cases h0 : k=0
  · rw [h0]
    exact hs.trans (by norm_num [radius])
  · have hk : 0 < k := Nat.pos_of_ne_zero h0
    have hmin : ¬ radius ((k-1)+2) ≤ a := Nat.find_min h (show k-1 < k by omega)
    rw [show (k-1)+2=k+1 by omega] at hmin
    rw [nearShell_radius_double (k+1)]
    exact (lt_of_not_ge hmin).le

set_option maxHeartbeats 500000 in
/-- An integrated nonnegative error on dyadic shells controls every real
shell of comparable width. The dyadic hypothesis may use a wider power window. -/
theorem nearShell_real_window_of_dyadic (F : ℕ → ℝ → ℝ) (hF : ∀ n t, 0 ≤ F n t)
    (hInt : ∀ n : ℕ, 0 < n → ∀ b : ℝ, 0 < b → b ≤ 1/4 →
      IntervalIntegrable (F n) volume (1/2+b) (1/2+2*b))
    (hDyadic : ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, let b := radius (k+1)
        (n:ℝ)^(-1+γ) ≤ b → b ≤ (n:ℝ)^(-γ) → (∫ t in (1/2+b)..(1/2+2*b), F n t) ≤ ε*b) :
    ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), F n t) ≤ ε*a := by
  intro ε hε γ hγ hγ'
  let τ := γ/2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ < 1/2 := by dsimp [τ]; linarith
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLarge := ((tendsto_rpow_atTop hτ).comp hN).eventually_ge_atTop 2
  have hSmall := ((tendsto_rpow_neg_atTop hγ).comp hN).eventually_le_const (show 0 < (1/8:ℝ) by norm_num)
  filter_upwards [hDyadic (ε/3) (by positivity) τ hτ hτ',hLarge,hSmall,eventually_gt_atTop (0:ℕ)] with n hn hlarge hsmall hn₀
  intro a hlo hup
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have ha : 0 < a := (Real.rpow_pos_of_pos hnR _).trans_le hlo
  have has : a ≤ 1/8 := hup.trans hsmall
  obtain ⟨k,hba,hab⟩ := nearShell_enclosing_dyadic ha has
  let b := radius (k+2)
  have hb : 0 < b := by dsimp [b,radius]; positivity
  have hba' : b ≤ a := hba
  have hab' : a ≤ 2*b := hab
  have hr : 2*b = radius (k+1) := nearShell_radius_double (k+1)
  have hlo' : 2*(n:ℝ)^(-1+τ) ≤ (n:ℝ)^(-1+γ) := by
    calc
      _ ≤ (n:ℝ)^τ*(n:ℝ)^(-1+τ) := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hnR.le _)
      _ = _ := by rw [← Real.rpow_add hnR]; congr 1; dsimp [τ]; ring
  have hup' : 2*(n:ℝ)^(-γ) ≤ (n:ℝ)^(-τ) := by
    calc
      _ ≤ (n:ℝ)^τ*(n:ℝ)^(-γ) := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hnR.le _)
      _ = _ := by rw [← Real.rpow_add hnR]; congr 1; dsimp [τ]; ring
  have hbl : (n:ℝ)^(-1+τ) ≤ b := by linarith only [hlo'.trans hlo,hab']
  have hbu : 2*b ≤ (n:ℝ)^(-τ) := by linarith only [hup',hup,hba']
  have hbl' : (n:ℝ)^(-1+τ) ≤ radius (k+1) := by rw [← hr]; linarith only [hbl,hb]
  have hb₂ : 2*b ≤ 1/4 := by linarith only [has,hba']
  have hi₁ := hInt n hn₀ b hb (by linarith)
  have hi₂ := hInt n hn₀ (2*b) (by positivity) hb₂
  have hsmall₁ : (∫ t in (1/2+b)..(1/2+2*b), F n t) ≤ (ε/3)*b :=
    hn (k+1) hbl (by linarith only [hbu,hb])
  have hsmall₂ : (∫ t in (1/2+2*b)..(1/2+2*(2*b)), F n t) ≤ (ε/3)*(2*b) := by
    simpa only [← hr] using hn k hbl' (hr ▸ hbu)
  calc
    _ ≤ ∫ t in (1/2+b)..(1/2+2*(2*b)), F n t :=
      intervalIntegral.integral_mono_interval (by linarith only [hba']) (by linarith only [ha])
        (by linarith only [hab']) (Eventually.of_forall (hF n)) (hi₁.trans hi₂)
    _ = (∫ t in (1/2+b)..(1/2+2*b), F n t) + ∫ t in (1/2+2*b)..(1/2+2*(2*b)), F n t := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    _ ≤ ε*a := (add_le_add hsmall₁ hsmall₂).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hba' hε.le])

theorem normalizedShellRecovery_real_window (h : normalizedShellRecovery) :
    ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), |(n:ℝ)*tilt t*hit t n-1|) ≤ ε*a := by
  let F (n : ℕ) (t : ℝ) := |(n:ℝ)*tilt t*hit t n-1|
  apply nearShell_real_window_of_dyadic F (fun _ _ => abs_nonneg _)
  · intro n _ b hb _
    have ht (t : ℝ) (ht' : t ∈ Icc (1/2+b) (1/2+2*b)) : 1+t ≠ 0 := by linarith [ht'.1]
    have hp : ContinuousOn tilt (Icc (1/2+b) (1/2+2*b)) :=
      (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id) ht
    have hhit : ContinuousOn (fun t => hit t n) (Icc (1/2+b) (1/2+2*b)) :=
      (continuous_slopeLength n).continuousOn.div (continuousOn_const.add continuousOn_id) ht
    have hC : ContinuousOn (F n) (Icc (1/2+b) (1/2+2*b)) :=
      (((continuousOn_const.mul hp).mul hhit).sub continuousOn_const).abs
    exact hC.intervalIntegrable_of_Icc (by linarith)
  · intro ε hε γ hγ hγ'
    filter_upwards [h ε hε γ hγ hγ'] with n hn
    intro k b hlo hup
    have hb : 0 < b := by dsimp [b,radius]; positivity
    exact (div_le_iff₀ hb).mp (hn k hlo hup)

theorem terminalShellLaplaceLaw_real_window (h : terminalShellLaplaceLaw) :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), |normalizedShellLaplace n A t-A/(1+A)|) ≤ ε*a := by
  intro A hA
  let F n t := |normalizedShellLaplace n A t-A/(1+A)|
  apply nearShell_real_window_of_dyadic F (fun _ _ => abs_nonneg _) _ (h A hA)
  intro n hn b hb _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi := intervalIntegrable_normalizedShellLaplace (m := n) hb hA (fun t ht => by
    have hden : 0 < 1+t := by linarith [ht.1]
    refine ⟨mul_pos hn' (div_pos (by linarith [ht.1]) hden),?_⟩
    exact (div_le_iff₀ hden).mpr (by linarith))
  exact (hi.sub intervalIntegrable_const).abs

/-- The exact real-width local coefficient in Round 18, (10). -/
theorem mainShellLimit_real_window_of_normalizedShellRecovery (h : normalizedShellRecovery) :
    ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        |(n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), slopeLength n t)-9/4*Real.log 2| ≤ ε := by
  intro ε hε γ hγ hγ'
  let σ := min (ε/8) (1/4)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  have hPow := (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [normalizedShellRecovery_real_window h (ε/8) (by positivity) γ hγ hγ',
    hPow.eventually_le_const hσ,eventually_gt_atTop (0:ℕ)] with n hn hsmall hn₀
  intro a hlo hup
  have hnR : (0:ℝ) < n := by exact_mod_cast hn₀
  have ha : 0 < a := (Real.rpow_pos_of_pos hnR _).trans_le hlo
  have haσ : a ≤ σ := hup.trans hsmall
  have ha' : a ≤ 1/4 := haσ.trans (min_le_right _ _)
  have hErr : shellRecoveryError n a ≤ ε/8 := (div_le_iff₀ ha).mpr (hn a hlo hup)
  exact (shell_recovery_bound n ha ha').trans (by linarith only [hErr,haσ.trans (min_le_left _ _)])

/-- The inclusive terminal index in the original third-moment statement
follows from the strict block-index convention at a wider power window. -/
theorem shellStepThirdMoment_through_terminal (h : shellStepThirdMoment) :
    ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
        (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) → ∀ i ≤ n,
          ((∫ t in (1/2+a)..(1/2+2*a), ∫ x in Icc (0:ℝ) 1,
            |Z (i+1) t x-Z i t x|^3)/a) ≤ C*(a+(i:ℝ)*a^3) := by
  intro γ hγ hγ'
  let τ := γ/2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨C,hC,hC'⟩ := h τ hτ hτ'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  intro a hlo hup i hi
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N (2:ℕ)) hn)
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hnR : 0 < (n:ℝ) := by linarith
  have hm : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have hneg : -1+τ ≤ 0 := by linarith
  have hlow : (((n+1:ℕ):ℝ)^(-1+τ)) ≤ a :=
    (Real.rpow_le_rpow_of_nonpos hnR hm hneg).trans
      ((Real.rpow_le_rpow_of_exponent_le hn₁ (by dsimp [τ]; linarith)).trans hlo)
  have hmn : ((n+1:ℕ):ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith only [hn₂,mul_nonneg (sub_nonneg.mpr hn₂) hnR.le]
  have hup' : a ≤ (((n+1:ℕ):ℝ)^(-τ)) := hup.trans (calc
    _ = ((n:ℝ)^2)^(-τ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
      congr 1
      dsimp [τ]
      norm_num
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hmn (neg_nonpos.mpr hτ.le))
  exact hN (n+1) ((le_trans (le_max_left N (2:ℕ)) hn).trans (Nat.le_succ n)) a hlow hup' i (Nat.lt_succ_of_le hi)

end Favard
