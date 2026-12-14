import Favard.TiltedPositiveAngularMoment
import Favard.BalancedHistoryLayers

/-! Conditional Markov on the covering bins gives the increasing moment lines. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard.TiltedPositiveAngular

theorem historyRU_moment_on_cover {ι : Type*} [Fintype ι] {r N b : ℕ}
    (P : List ℤ) (h : ℤ) {K ρ : ℝ} {S : ι → Set ℝ}
    (hmeas : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hstrip : ∀ i, S i ⊆ strip)
    (hm : ∀ i, IntegrableOn (fun u => (historyRU P h b u)^r) (S i) ∧
      (∫ u in S i, (historyRU P h b u)^r) ≤
        volume.real (S i) * K^r * ((b:ℝ)+1)^N * ρ^b) :
    IntegrableOn (fun u => (historyRU P h b u)^r) (⋃ i, S i) ∧
    (∫ u in ⋃ i, S i, (historyRU P h b u)^r) ≤
      volume.real (⋃ i, S i) * K^r * ((b:ℝ)+1)^N * ρ^b := by
  refine ⟨integrableOn_finite_iUnion.mpr (fun i => (hm i).1), ?_⟩
  have hfin (i : ι) : volume (S i) ≠ ⊤ :=
    ((measure_mono (hstrip i)).trans_lt isCompact_Icc.measure_lt_top).ne
  rw [integral_iUnion_fintype hmeas hdisj (fun i => (hm i).1),
    measureReal_iUnion_fintype hdisj hmeas hfin]
  simp_rw [sum_mul]
  exact sum_le_sum fun i _ => (hm i).2

/-- Every retained point satisfies the raw increasing line. The exceptional
budget uses the measure of the covering layer and the polynomial block loss. -/
theorem historyRU_cover_markov {ι : Type*} [Fintype ι] (h : ℤ)
    {r : ℕ} (hr : 0 < r) {C ρ c₀ : ℝ}
    (hm : SpatialMoment h r C ρ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ (a c : ι → ℝ) (P : List ℤ) (b : ℕ) (K A s w v : ℝ),
      0 < P.length → (∀ i, c₀ ≤ c i) → (∀ i, c i ≤ 1/2) →
      (∀ i, meshBin (a i) (c i) P.length 0 ⊆ strip) →
      Pairwise (fun i j => Disjoint (meshBin (a i) (c i) P.length 0)
        (meshBin (a j) (c j) P.length 0)) → 0 ≤ K → 0 ≤ A →
      (∀ i, ∀ u ∈ meshBin (a i) (c i) P.length 0,
        activeMass (meshBin (a i) (c i) P.length 0) P ≤ K*(4*historyDU P u)) →
      volume.real (⋃ i, meshBin (a i) (c i) P.length 0) ≤ A*Real.exp (-s*w) →
      ρ ≤ Real.exp (v*r) →
      volume.real {u ∈ ⋃ i, meshBin (a i) (c i) P.length 0 |
          Real.exp ((1-s)*w/r+v*b) < historyRU P h b u} ≤
        A*K^r*((b:ℝ)+1)^N*Real.exp (-w) := by
  obtain ⟨N,hN⟩ := historyRU_moment_on_bin h hr hm hC hρ hc₀
  refine ⟨N,?_⟩
  intro a c P b K A s w v hP hc hc' hstrip hdisj hK hA hnorm hsize hrate
  let S (i : ι) := meshBin (a i) (c i) P.length 0
  let T := ⋃ i, S i
  let F := historyRU P h b
  let μ := volume.restrict T
  let G := {u | Real.exp ((1-s)*w/r+v*b) < F u}
  have hT : T ⊆ strip := iUnion_subset hstrip
  have hTmeas : MeasurableSet T := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
  have hμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (measure_mono hT).trans_lt isCompact_Icc.measure_lt_top⟩
  obtain ⟨hI,hB⟩ := historyRU_moment_on_cover P h
    (S := S) (fun _ => measurableSet_Ioc) hdisj hstrip
    (fun i => hN (a i) (c i) P b K hP (hc i) (hc' i) (hstrip i) hK (hnorm i))
  have hB' : (∫ u, F u^r ∂μ) ≤
      (A*K^r*((b:ℝ)+1)^N)*Real.exp (-s*w+v*r*b) := by
    have hpow := pow_le_pow_left₀ hρ hrate b
    have hmul : 0 ≤ K^r * ((b:ℝ)+1)^N := by positivity
    calc
      _ ≤ volume.real T * K^r * ((b:ℝ)+1)^N * ρ^b := hB
      _ = volume.real T * (K^r * ((b:ℝ)+1)^N) * ρ^b := by ring
      _ ≤ (A*Real.exp (-s*w)) * (K^r * ((b:ℝ)+1)^N) * (Real.exp (v*r))^b :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsize hmul) hpow (pow_nonneg hρ _)
          (by positivity)
      _ = _ := by rw [Real.exp_add, mul_comm (v*r) (b:ℝ), Real.exp_nat_mul]; ring
  have hMarkov := balancedHistory_conditional_markov (μ := μ) (F := F)
    (s := s) (w := w) (v := v) (b := (b:ℝ)) hr (historyRU_nonneg P h b) hI hB'
  change volume.real (T ∩ G) ≤ _
  rw [Set.inter_comm T G, ← measureReal_restrict_apply' hTmeas]
  exact hMarkov

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.historyRU_cover_markov
