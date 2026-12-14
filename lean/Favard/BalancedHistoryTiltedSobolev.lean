import Favard.BalancedHistoryTiltedPhysical
import Favard.RelativeSpatialPartition

/-! For short suffixes the active-mass estimate and frozen frequency energy
imply the endpoint weighted square decay on the full normalized interval. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology NNReal
namespace Favard.TiltedPositiveAngular

open BalancedSchedule

def endpointSpaceEnergy (e : Bool) (h : ℤ) (n : ℕ) (x U : ℝ) : ℝ :=
  if e then deriv (fun V => tiltedFrozenIncrement h n V x) U ^2
  else tiltedFrozenIncrement h n U x ^2

theorem endpointSpaceEnergy_nonneg (e : Bool) (h : ℤ) (n : ℕ) (x U : ℝ) :
    0 ≤ endpointSpaceEnergy e h n x U := by cases e <;> exact sq_nonneg _

theorem measurable_endpointSpaceEnergy (e : Bool) (h : ℤ) (n : ℕ) :
    Measurable (Function.uncurry (endpointSpaceEnergy e h n)) := by
  have hc : Continuous (Function.uncurry fun x U => tiltedFrozenIncrement h n U x) :=
    show Continuous ((fun p : ℝ × ℝ => tiltedFrozenIncrement h n p.1 p.2) ∘ Prod.swap) from
      (tiltedFrozenIncrement_continuous h n).comp continuous_swap
  cases e
  · exact hc.measurable.pow_const 2
  · exact (measurable_deriv_with_param hc).pow_const 2

theorem endpointSpaceEnergy_off (e : Bool) (h : ℤ) (n : ℕ) {U x : ℝ}
    (hU : U ∈ Set.Ioo (0:ℝ) 3) (hx : 1 ≤ |x|) :
    endpointSpaceEnergy e h n x U = 0 := by
  cases e
  · simp [endpointSpaceEnergy, tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hU) hx]
  · have he : (fun V => tiltedFrozenIncrement h n V x) =ᶠ[𝓝 U] (fun _ => 0) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hU) fun V hV =>
        tiltedFrozenIncrement_off h n (Ioo_subset_Icc_self hV) hx
    simp [endpointSpaceEnergy,he.deriv_eq]

theorem integrable_endpointSpaceEnergy (e : Bool) (h : ℤ) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 3) :
    Integrable (Function.uncurry (endpointSpaceEnergy e h n))
      (volume.prod (volume.restrict (Set.Icc a b))) := by
  let J := Set.Icc a b
  let S := Set.Icc (-1:ℝ) 1
  have hB : ∃ B : ℝ, ∀ x ∈ S, ∀ U ∈ J, ‖endpointSpaceEnergy e h n x U‖ ≤ B := by
    cases e
    · obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (S ×ˢ J)).exists_bound_of_continuousOn
        (((tiltedFrozenIncrement_continuous h n).comp continuous_swap).pow 2).continuousOn
      exact ⟨B,fun x hx U hU => hB (x,U) ⟨hx,hU⟩⟩
    · obtain ⟨K,hK⟩ := tiltedFrozenIncrement_param_lip h n
      refine ⟨(K:ℝ)^2,fun x _ U _ => ?_⟩
      simpa only [endpointSpaceEnergy,ite_true, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (deriv (fun V => tiltedFrozenIncrement h n V x) U)),sq_abs]
        using pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz (x₀:=U) (hK x)) 2
  obtain ⟨B,hB⟩ := hB
  let f := S.indicator (fun _ => B)
  have hf : Integrable f := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hi := hf.mul_prod (integrableOn_const (C:=(1:ℝ)) (s:=J) (μ:=volume) measure_Icc_lt_top.ne)
  apply hi.mono' (measurable_endpointSpaceEnergy e h n).aestronglyMeasurable
  have hmem : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict J), p.2 ∈ J :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with p hp
  rcases p with ⟨x,U⟩
  change ‖endpointSpaceEnergy e h n x U‖ ≤ f x*1
  by_cases hx : x ∈ S
  · simpa [f,hx] using hB x hx U hp
  · have hh : 1 ≤ |x| := le_of_not_gt fun H => hx ⟨(abs_lt.mp H).1.le,(abs_lt.mp H).2.le⟩
    have hU : U ∈ Set.Ioo (0:ℝ) 3 := ⟨ha.trans_le hp.1,hp.2.trans_lt hb⟩
    simp [endpointSpaceEnergy_off e h n hU hh,f,hx]

/-- Convert both frozen Fourier energies to the weighted square estimate on a
single actual angular bin. The mass coefficient may depend on the prefix. -/
theorem historyAnchoredIncrementU_bin_fourier (P₀ P : List ℤ) (h : ℤ) (n : ℕ) {a b C : ℝ}
    (hab : a < b) (ha : 0 < a) (hb : b < 3) (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C)
    (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P₀ U)
    (hMass : ∀ U ∈ Set.Icc a b, activeMass (Set.Icc a b) P ≤ C*historyDU P₀ U)
    (hInt : IntegrableOn (fun U => historyAnchoredIncrementU P₀ P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyAnchoredIncrementU P₀ P h n U ^ 2) ≤
      (C/4)^2*((4:ℝ)^P.length)⁻¹*
        ((2/(b-a))*(∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2) +
          (2*(b-a))*(∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2)) := by
  let E (e : Bool) (x : ℝ) := ∫ U in Set.Icc a b, endpointSpaceEnergy e h n x U
  let M (x : ℝ) := (2/(b-a))*E false x+(2*(b-a))*E true x
  have hEi (e : Bool) : Integrable (E e) :=
    (integrable_endpointSpaceEnergy e h n ha hb).integral_prod_left
  have hM : Integrable M := ((hEi false).const_mul _).add ((hEi true).const_mul _)
  have hM₀ (x : ℝ) : 0 ≤ M x := by
    have h₀ : 0 ≤ E false x := integral_nonneg (endpointSpaceEnergy_nonneg false h n x)
    have h₁ : 0 ≤ E true x := integral_nonneg (endpointSpaceEnergy_nonneg true h n x)
    dsimp only [M]
    positivity
  obtain ⟨K,hK⟩ := tiltedFrozenIncrement_param_lip h n
  have hMaj (U : ℝ) (hU : U ∈ Set.Icc a b) (x : ℝ) :
      tiltedFrozenIncrement h n U x ^ 2 ≤ M x := by
    have hh := relative_bin_sobolev (hK x) hab hU
    change (b-a)*tiltedFrozenIncrement h n U x^2 ≤ 2*E false x+2*(b-a)^2*E true x at hh
    calc
      _ ≤ (2*E false x+2*(b-a)^2*E true x)/(b-a) :=
        (le_div_iff₀ (sub_pos.mpr hab)).mpr (by simpa only [mul_comm] using hh)
      _ = _ := by dsimp only [M]; field_simp
  have hf := historyAnchoredIncrementU_bin_square P₀ P h n hstrip measurableSet_Icc hC hD hMass hInt hM hM₀ hMaj
  have hF₀ : (∫ x, E false x) = ∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2 := by
    rw [show (∫ x, E false x) = ∫ U in Set.Icc a b, ∫ x, endpointSpaceEnergy false h n x U from
      integral_integral_swap (integrable_endpointSpaceEnergy false h n ha hb)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro U hU
    exact endpointIncrement_plancherel h n ⟨ha.le.trans hU.1,hU.2.trans hb.le⟩
  have hF₁ : (∫ x, E true x) = ∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2 := by
    rw [show (∫ x, E true x) = ∫ U in Set.Icc a b, ∫ x, endpointSpaceEnergy true h n x U from
      integral_integral_swap (integrable_endpointSpaceEnergy true h n ha hb)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro U hU
    exact endpointIncrement_deriv_plancherel h n ⟨ha.trans_le hU.1,hU.2.trans_lt hb⟩
  dsimp only [M] at hf
  rw [integral_add ((hEi false).const_mul _) ((hEi true).const_mul _),integral_const_mul,
    integral_const_mul,hF₀,hF₁] at hf
  exact hf

/-- The full zone estimate before inserting the correlated Fourier bounds. -/
theorem historyAnchoredIncrementU_zone_fourier (P₀ P : List ℤ) (h : ℤ) (n : ℕ) {a b C : ℝ}
    (hab : a < b) (ha : 0 < a) (hb : b < 3) (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C)
    (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P₀ U)
    (hMass : ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      d-c ≤ 3/(128*(4:ℝ)^P.length) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) P ≤ C*historyDU P₀ U)
    (hInt : IntegrableOn (fun U => historyAnchoredIncrementU P₀ P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyAnchoredIncrementU P₀ P h n U ^ 2) ≤
      (2*(C/4)^2*(128/3+1/(b-a)))*
        ((∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2) +
          (((4:ℝ)^P.length)⁻¹)^2 *
            (∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2)) := by
  let δ := ((4:ℝ)^P.length)⁻¹
  let A : ℝ := 128/3
  let B := A+1/(b-a)
  let D := 2*(C/4)^2
  let E (e : Bool) (U : ℝ) :=
    if e then ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2
    else ∫ s, ‖endpointSymbolDiff h n U s‖^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA : 1 ≤ A := by norm_num [A]
  have hB : 1 ≤ B := hA.trans (le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr hab.le)))
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hEi (e : Bool) : IntegrableOn (E e) (Set.Icc a b) := by
    refine (integrable_endpointSpaceEnergy e h n ha hb).integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with U hU
    have hp : U ∈ Set.Ioo (0:ℝ) 3 := ⟨ha.trans_le hU.1,hU.2.trans_lt hb⟩
    cases e
    · exact endpointIncrement_plancherel h n (Ioo_subset_Icc_self hp)
    · exact endpointIncrement_deriv_plancherel h n hp
  obtain ⟨N,L,x,hL,hLδ,hδL,h₀,hN,hmono,hstep⟩ :=
    relative_equal_bins hab hδ hδ₁ (zero_lt_one.trans_le hA)
  have hL₁ : L ≤ δ := hLδ.trans ((div_le_self hδ.le hA))
  have hcoeff₀ : D*(δ/L) ≤ D*B := mul_le_mul_of_nonneg_left hδL hD₀
  have hcoeff₁ : D*(δ*L) ≤ D*B*δ^2 := by
    calc
      _ ≤ D*δ^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL₁ hδ.le) hD₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD₀ hB) (sq_nonneg _)
  have hE (e : Bool) (U : ℝ) : 0 ≤ E e U := by cases e <;> exact integral_nonneg fun _ => sq_nonneg _
  have hbin (j : ℕ) (hj : j ∈ range N) :
      (∫ U in Set.Icc (x j) (x (j+1)), historyAnchoredIncrementU P₀ P h n U ^ 2) ≤
        (D*B)*((∫ U in Set.Icc (x j) (x (j+1)), E false U) +
          δ^2*(∫ U in Set.Icc (x j) (x (j+1)), E true U)) := by
    have hj₀ : a ≤ x j := h₀ ▸ hmono.monotone (Nat.zero_le j)
    have hj₁ : x (j+1) ≤ b := hN ▸ hmono.monotone (Nat.succ_le_of_lt (mem_range.mp hj))
    have hsub := Set.Icc_subset_Icc hj₀ hj₁
    have hd : x (j+1)-x j ≤ 3/(128*(4:ℝ)^P.length) := by
      rw [hstep j]
      refine hLδ.trans_eq ?_
      dsimp [δ,A]; field_simp
    have hh := historyAnchoredIncrementU_bin_fourier P₀ P h n (hmono (Nat.lt_succ_self j)) (ha.trans_le hj₀)
      (hj₁.trans_lt hb) (hsub.trans hstrip) hC (fun U hU => hD U (hsub hU))
      (hMass _ _ (hmono.monotone (Nat.le_succ _)) hsub hd) (hInt.mono_set hsub)
    rw [hstep j] at hh
    let V (e : Bool) := ∫ U in Set.Icc (x j) (x (j+1)), E e U
    have hV (e : Bool) : 0 ≤ V e := integral_nonneg (hE e)
    refine hh.trans ?_
    change (C/4)^2*δ*((2/L)*V false+(2*L)*V true) ≤ (D*B)*(V false+δ^2*V true)
    calc
      _ = (D*(δ/L))*V false + (D*(δ*L))*V true := by dsimp [D]; ring
      _ ≤ (D*B)*V false+(D*B*δ^2)*V true :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff₀ (hV false))
          (mul_le_mul_of_nonneg_right hcoeff₁ (hV true))
      _ = _ := by ring
  have hsum := sum_le_sum hbin
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hsum
  rw [relative_sum_bins h₀ hN hmono.monotone hInt,
    relative_sum_bins h₀ hN hmono.monotone (hEi false),
    relative_sum_bins h₀ hN hmono.monotone (hEi true)] at hsum
  exact hsum

/-- Convert both frozen Fourier energies to the weighted square estimate on a
single actual angular bin. The mass coefficient may depend on the prefix. -/
theorem historyIncrementU_bin_fourier (P : List ℤ) (h : ℤ) (n : ℕ) {a b C : ℝ}
    (hab : a < b) (ha : 0 < a) (hb : b < 3) (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C)
    (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P U)
    (hMass : ∀ U ∈ Set.Icc a b, activeMass (Set.Icc a b) P ≤ C*historyDU P U)
    (hInt : IntegrableOn (fun U => historyIncrementU P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyIncrementU P h n U ^ 2) ≤
      (C/4)^2*((4:ℝ)^P.length)⁻¹*
        ((2/(b-a))*(∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2) +
          (2*(b-a))*(∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2)) := by
  simpa only [historyAnchoredIncrementU_self] using
    historyAnchoredIncrementU_bin_fourier P P h n hab ha hb hstrip hC hD hMass
      (by simpa only [historyAnchoredIncrementU_self] using hInt)

/-- The full zone estimate before inserting the correlated Fourier bounds. -/
theorem historyIncrementU_zone_fourier (P : List ℤ) (h : ℤ) (n : ℕ) {a b C : ℝ}
    (hab : a < b) (ha : 0 < a) (hb : b < 3) (hstrip : Set.Icc a b ⊆ strip) (hC : 0 ≤ C)
    (hD : ∀ U ∈ Set.Icc a b, 0 < historyDU P U)
    (hMass : ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      d-c ≤ 3/(128*(4:ℝ)^P.length) →
      ∀ U ∈ Set.Icc c d, activeMass (Set.Icc c d) P ≤ C*historyDU P U)
    (hInt : IntegrableOn (fun U => historyIncrementU P h n U ^ 2) (Set.Icc a b)) :
    (∫ U in Set.Icc a b, historyIncrementU P h n U ^ 2) ≤
      (2*(C/4)^2*(128/3+1/(b-a)))*
        ((∫ U in Set.Icc a b, ∫ s, ‖endpointSymbolDiff h n U s‖^2) +
          (((4:ℝ)^P.length)⁻¹)^2 *
            (∫ U in Set.Icc a b, ∫ s, ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2)) := by
  simpa only [historyAnchoredIncrementU_self] using
    historyAnchoredIncrementU_zone_fourier P P h n hab ha hb hstrip hC hD hMass
      (by simpa only [historyAnchoredIncrementU_self] using hInt)

end Favard.TiltedPositiveAngular
