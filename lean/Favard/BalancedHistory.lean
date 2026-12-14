import Favard.DelayedMomentIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! History estimates on the two terminal balanced-law zones. -/

noncomputable section
open Set MeasureTheory
namespace Favard

abbrev balancedHistoryM : ℝ := 999000993 / 1000000000

theorem balancedHistory_gap : 1 - balancedHistoryM * delayedHistoryP =
    (999061063 : ℝ) / 10000000000000 := by norm_num [balancedHistoryM, delayedHistoryP]

/-- Split the running maximum at the initial prefix; each later prefix can be restarted. -/
theorem balancedHistory_restart {j n : ℕ} (hjn : j ≤ n) {t A B : ℝ}
    (ht : 1/2 < t) (hu : t ≤ 1) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hprefix : exteriorT j t ≤ A)
    (hrestart : ∀ k ∈ Finset.Icc j n, exteriorQ k n t ≤ B) :
    exteriorT n t ≤ A * B := by
  rcases exteriorHistory_split hjn t with h | ⟨k,hk,h⟩
  · have he : exteriorT n t = exteriorT j t * exteriorQ j n t := by
      unfold exteriorT exteriorQ
      rw [h]
      field_simp [(energyIncrement_pos j ht hu).ne']
    rw [he]
    exact mul_le_mul hprefix (hrestart j (Finset.mem_Icc.mpr ⟨le_rfl,hjn⟩))
      (div_nonneg (energyIncrement_nonneg j t) (energyIncrement_nonneg n t)) (by linarith)
  · have he : exteriorT n t = exteriorQ k n t := by rw [exteriorT,h,exteriorQ]
    exact he ▸ (hrestart k hk).trans (le_mul_of_one_le_left hB hA)

/-- A finite family of exceptional sets accounts for every slope above the final threshold. -/
theorem balancedHistory_exceptional_union {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsFiniteMeasure μ] {Z : Set ℝ} {j n : ℕ} (hjn : j ≤ n) {w : ℝ}
    (hZ : ∀ t ∈ Z, 1/2 < t ∧ t ≤ 1) (bad : ι → Set ℝ) (cost : ι → ℝ)
    (hbad : ∀ i, μ.real (bad i) ≤ cost i)
    (hgood : ∀ t ∈ Z, (∀ i, t ∉ bad i) → ∃ A B : ℝ,
      1 ≤ A ∧ 0 ≤ B ∧ exteriorT j t ≤ A ∧
      (∀ k ∈ Finset.Icc j n, exteriorQ k n t ≤ B) ∧ A * B ≤ Real.exp (balancedHistoryM*w)) :
    μ.real {t ∈ Z | Real.exp (balancedHistoryM*w) < exteriorT n t} ≤ ∑ i, cost i := by
  apply (measureReal_mono (s₂ := ⋃ i, bad i) ?_).trans
    ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ => hbad i)))
  intro t ht
  by_contra h
  have hn : ∀ i, t ∉ bad i := by simpa using h
  obtain ⟨A,B,hA,hB,hpre,hr,hfinal⟩ := hgood t ht.1 hn
  exact ht.2.not_ge ((balancedHistory_restart hjn (hZ t ht.1).1 (hZ t ht.1).2 hA hB hpre hr).trans hfinal)

/-- Tail estimate after enlarging the fixed prefactor to cover every nonnegative threshold. -/
def balancedHistoryTail (a b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (w : ℝ), 0 ≤ w →
    (volume.restrict (Ioc a b)).real {t | Real.exp (balancedHistoryM*w) < exteriorT n t} ≤
      K*((n:ℝ)+1)^d * Real.exp (-w)

/-- Layer cake on the actual running ratios, with the exact endpoint schedule exponent.
The Pareto integral is finite by the strict rational gap. -/
theorem balancedHistory_moment_of_tail {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (htail : balancedHistoryTail a b) : delayedHistoryMomentInput a b := by
  obtain ⟨K,hK,d,ht⟩ := htail
  let μ := volume.restrict (Ioc a b)
  let V := μ.real Set.univ
  let u : ℝ := -(balancedHistoryM * delayedHistoryP)⁻¹
  have hu : u < -1 := by norm_num [u,balancedHistoryM,delayedHistoryP]
  let J := ∫ x : ℝ in Ioi 1, x ^ u
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi (fun x hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hV : 0 ≤ V := measureReal_nonneg
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  refine ⟨V+K*J, add_nonneg hV (mul_nonneg hK hJ),d,?_⟩
  intro n
  let P := ((n:ℝ)+1)^d
  have hP : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)
  let f (t : ℝ) := exteriorT n t ^ delayedHistoryP
  have hn (t : ℝ) : 0 ≤ exteriorT n t :=
    div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)
  have hf : Integrable f μ := (((exteriorT_continuousOn ha hb n).rpow_const
    (fun _ _ => Or.inr (by norm_num [delayedHistoryP]))).intervalIntegrable_of_Icc hab).1
  let g (x : ℝ) := μ.real {t | x < f t}
  have hg : Measurable g :=
    (Antitone.measurable (show Antitone (fun x : ℝ => μ {t | x < f t}) from
      fun _ _ h => measure_mono (fun _ ht => lt_of_le_of_lt h ht))).ennreal_toReal
  have hgV (x : ℝ) : g x ≤ V := measureReal_mono (subset_univ _)
  have hpow (x : ℝ) (hx : 1 < x) : g x ≤ K*P*x^u := by
    let w := Real.log x / (balancedHistoryM*delayedHistoryP)
    have hw : 0 ≤ w := div_nonneg (Real.log_nonneg hx.le) (by norm_num [balancedHistoryM,delayedHistoryP])
    have he : Real.exp (balancedHistoryM*w) ^ delayedHistoryP = x := by
      rw [← Real.exp_mul, show balancedHistoryM*w*delayedHistoryP = Real.log x by
        dsimp [w,balancedHistoryM,delayedHistoryP]; ring, Real.exp_log (by linarith)]
    have hsub : {t | x < f t} ⊆ {t | Real.exp (balancedHistoryM*w) < exteriorT n t} := by
      intro t h
      change Real.exp (balancedHistoryM*w) < exteriorT n t
      by_contra! hf'
      exact h.not_ge ((Real.rpow_le_rpow (hn t) hf' (by norm_num [delayedHistoryP])).trans he.le)
    have hfac : Real.exp (-w) = x ^ u := by
      rw [Real.rpow_def_of_pos (by linarith)]; congr 1; dsimp [w,u]; ring
    exact (measureReal_mono (μ := μ) hsub).trans (hfac ▸ ht n w hw)
  have hc : IntegrableOn (fun _ : ℝ => V) (Ioc 0 1) := integrableOn_const (by simp [Real.volume_Ioc])
  have hd : IntegrableOn (fun x : ℝ => K*P*x^u) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hu zero_lt_one).const_mul _
  have hsmall : IntegrableOn g (Ioc 0 1) := hc.mono' hg.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg : 0 ≤ g x)]; exact hgV x)
  have hlarge : IntegrableOn g (Ioi 1) := hd.mono' hg.aestronglyMeasurable <| by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg : 0 ≤ g x)]
    exact hpow x hx
  have hs : (∫ x in Ioc (0:ℝ) 1, g x) ≤ V := by
    have := setIntegral_mono_on hsmall hc measurableSet_Ioc (fun x _ => hgV x)
    simpa [Real.volume_real_Ioc] using this
  have hl : (∫ x in Ioi (1:ℝ), g x) ≤ K*P*J := by
    simpa [integral_const_mul,J] using setIntegral_mono_on hlarge hd measurableSet_Ioi hpow
  have hsplit : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left zero_le_one]
  change (∫ t, f t ∂μ) ≤ (V+K*J)*P
  rw [hf.integral_eq_integral_meas_lt (.of_forall fun t => Real.rpow_nonneg (hn t) _),← hsplit,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hsmall hlarge]
  change (∫ x in Ioc (0:ℝ) 1, g x) + (∫ x in Ioi (1:ℝ), g x) ≤ _
  nlinarith only [hs,hl,mul_nonneg hV (sub_nonneg.mpr hP)]

end Favard
