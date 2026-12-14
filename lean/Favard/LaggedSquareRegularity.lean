import Favard.LaggedSquareBins
import Favard.TentBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Continuity, a uniform angular Lipschitz bound and integrability
of both actual spatial energies. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped NNReal Topology
namespace Favard

set_option maxHeartbeats 1500000

theorem laggedMixedTent_joint_continuous (P : List ℝ) :
    Continuous (fun p : ℝ × ℝ => laggedMixedTransfer (3*p.1) P tent p.2) := by
  induction P with
  | nil => unfold laggedMixedTransfer tent; fun_prop
  | cons h P ih =>
    have hc (i j : Fin 3) : Continuous (fun p : ℝ × ℝ =>
        laggedMixedTransfer (3*p.1) P tent
          (4*p.2+transferStep i*(3*p.1)+transferStep j*(3-3*p.1))) := by
      exact ih.comp (show Continuous (fun p : ℝ × ℝ =>
        (p.1, 4*p.2+transferStep i*(3*p.1)+transferStep j*(3-3*p.1))) by fun_prop)
    have hc' (i j : Fin 3) : Continuous (fun p : ℝ × ℝ => laggedTiltProb h i j *
        laggedMixedTransfer (3*p.1) P tent
          (4*p.2+transferStep i*(3*p.1)+transferStep j*(3-3*p.1))) :=
      (continuous_const (y:=laggedTiltProb h i j)).mul (hc i j)
    unfold laggedMixedTransfer laggedTiltedTransfer
    exact (continuous_const (y:=(4:ℝ))).mul
      (continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
        continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => hc' i j)

theorem laggedMixedTent_moving_bound (P : List ℝ) (A B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ C x z w : ℝ,
      |laggedMixedTransfer (3*z) P tent (A*x+B*z+C) -
        laggedMixedTransfer (3*w) P tent (A*x+B*w+C)| ≤ K*|z-w| := by
  classical
  induction P generalizing A B with
  | nil =>
    refine ⟨|B|,abs_nonneg _,fun C x z w => ?_⟩
    unfold laggedMixedTransfer
    refine (tent_lipschitz _ _).trans_eq ?_
    rw [show A*x+B*z+C-(A*x+B*w+C)=B*(z-w) by ring,abs_mul]
  | cons h P ih =>
    let S (i j : Fin 3) := 3*(transferStep i-transferStep j)
    let K (i j : Fin 3) : ℝ := Classical.choose (ih (4*A) (4*B+S i j))
    have hK (i j : Fin 3) := Classical.choose_spec (ih (4*A) (4*B+S i j))
    refine ⟨4*∑ i : Fin 3, ∑ j : Fin 3, laggedTiltProb h i j*K i j, ?_,?_⟩
    · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (laggedTiltProb_pos _ _ _).le (hK i j).1)
    intro C x z w
    let F (i j : Fin 3) (v : ℝ) := laggedMixedTransfer (3*v) P tent
      (4*(A*x+B*v+C)+transferStep i*(3*v)+transferStep j*(3-3*v))
    have he (i j : Fin 3) (v : ℝ) : F i j v = laggedMixedTransfer (3*v) P tent
        ((4*A)*x+(4*B+S i j)*v+(4*C+3*transferStep j)) := by
      unfold F S
      congr 1
      ring
    have hterm (i j : Fin 3) : |F i j z-F i j w| ≤ K i j*|z-w| := by
      rw [he,he]
      exact (hK i j).2 _ _ _ _
    change |4*(∑ i, ∑ j, laggedTiltProb h i j*F i j z) -
      4*(∑ i, ∑ j, laggedTiltProb h i j*F i j w)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),← sum_sub_distrib,mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_pos (laggedTiltProb_pos _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hterm i j) (laggedTiltProb_pos _ _ _).le

theorem laggedSuffix_param_lip (h : ℝ) (b : ℕ) :
    ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun z => laggedSuffixIncrement h b z x) := by
  obtain ⟨A,hA,hA'⟩ := laggedMixedTent_moving_bound (List.replicate (b+1) h) 1 0
  obtain ⟨B,hB,hB'⟩ := laggedMixedTent_moving_bound (List.replicate b h) 1 0
  refine ⟨⟨A+B,add_nonneg hA hB⟩,fun x => LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  let P := List.replicate (b+1) h
  let Q := List.replicate b h
  rw [Real.dist_eq,Real.dist_eq]
  change |(laggedMixedTransfer (3*z) P tent x - laggedMixedTransfer (3*z) Q tent x) -
    (laggedMixedTransfer (3*w) P tent x - laggedMixedTransfer (3*w) Q tent x)| ≤ (A+B)*|z-w|
  rw [show (laggedMixedTransfer (3*z) P tent x - laggedMixedTransfer (3*z) Q tent x) -
    (laggedMixedTransfer (3*w) P tent x - laggedMixedTransfer (3*w) Q tent x) =
    (laggedMixedTransfer (3*z) P tent x - laggedMixedTransfer (3*w) P tent x) -
    (laggedMixedTransfer (3*z) Q tent x - laggedMixedTransfer (3*w) Q tent x) by ring]
  apply (abs_sub _ _).trans
  rw [add_mul]
  exact add_le_add (by simpa using hA' 0 x z w) (by simpa using hB' 0 x z w)

theorem laggedSuffix_joint_continuous (h : ℝ) (b : ℕ) :
    Continuous (fun p : ℝ × ℝ => laggedSuffixIncrement h b p.1 p.2) :=
  (laggedMixedTent_joint_continuous (List.replicate (b+1) h)).sub
    (laggedMixedTent_joint_continuous (List.replicate b h))

theorem laggedSpaceEnergy_measurable (e : Bool) (h : ℝ) (b : ℕ) :
    Measurable (Function.uncurry (laggedSpaceEnergy e h b)) := by
  let f (u z : ℝ) : ℝ := laggedSuffixIncrement h b z u
  have hs : Continuous (fun p : ℝ × ℝ => (p.2,p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hsw := (laggedSuffix_joint_continuous h b).comp hs
  have hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    simpa only [Function.comp_def,f] using hsw
  cases e
  · change Measurable (fun p : ℝ × ℝ => (f p.1 p.2)^2)
    exact hc.measurable.pow_const 2
  · have hm : Measurable (fun p : ℝ × ℝ => deriv (f p.1) p.2) :=
      measurable_deriv_with_param (show Continuous f.uncurry from hc)
    change Measurable (fun p : ℝ × ℝ => (deriv (f p.1) p.2)^2)
    exact hm.pow_const 2

theorem laggedSpaceEnergy_off (e : Bool) (h : ℝ) (b : ℕ) {z u : ℝ}
    (hz : z ∈ Set.Ioo 0 1) (hu : u ∉ Set.Icc (-1:ℝ) 1) :
    laggedSpaceEnergy e h b u z = 0 := by
  have hs : 1 < |u| := lt_of_not_ge fun h => hu (abs_le.1 h)
  have hoff (w : ℝ) (hw : w ∈ Set.Ioo 0 1) : laggedSuffixIncrement h b w u = 0 :=
    laggedSuffixIncrement_off (Ioo_subset_Icc_self hw) hs _ _
  cases e
  · simp [laggedSpaceEnergy,hoff z hz]
  · have he : (fun w => laggedSuffixIncrement h b w u) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (fun w hw => hoff w hw)
    simp [laggedSpaceEnergy,he.deriv_eq]

theorem integrable_laggedSpaceEnergy (e : Bool) (h : ℝ) (b : ℕ) {c d : ℝ}
    (hc : 0 < c) (hd : d < 1) :
    Integrable (Function.uncurry (laggedSpaceEnergy e h b))
      (volume.prod (volume.restrict (Set.Icc c d))) := by
  let J := Set.Icc c d
  let S := Set.Icc (-1:ℝ) 1
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ S, ∀ z ∈ J, ‖laggedSpaceEnergy e h b u z‖ ≤ B := by
    cases e
    · obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (S ×ˢ J)).exists_bound_of_continuousOn
          ((((laggedSuffix_joint_continuous h b).comp
            (show Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) from continuous_swap)).pow 2).continuousOn)
      exact ⟨max 0 B,le_max_left _ _,fun u hu z hz => (hB (u,z) ⟨hu,hz⟩).trans (le_max_right _ _)⟩
    · obtain ⟨K,hK⟩ := laggedSuffix_param_lip h b
      refine ⟨(K:ℝ)^2,sq_nonneg _,fun u _ z _ => ?_⟩
      simpa only [laggedSpaceEnergy,ite_true,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (deriv (fun w => laggedSuffixIncrement h b w u) z)),sq_abs]
        using pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz (x₀ := z) (hK u)) 2
  obtain ⟨B,hB₀,hB⟩ := hB
  let f := S.indicator (fun _ => B)
  have hf : Integrable f := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have hi := hf.mul_prod (integrableOn_const (C := (1:ℝ)) (s := J) (μ := volume) measure_Icc_lt_top.ne)
  apply hi.mono' (laggedSpaceEnergy_measurable e h b).aestronglyMeasurable
  have hmem : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict J), p.2 ∈ J :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with p hp
  rcases p with ⟨u,z⟩
  change ‖laggedSpaceEnergy e h b u z‖ ≤ f u*1
  by_cases hu : u ∈ S
  · simpa [f,hu] using hB u hu z hp
  · have hz : z ∈ Set.Ioo 0 1 := ⟨hc.trans_le hp.1,hp.2.trans_lt hd⟩
    simp [laggedSpaceEnergy_off e h b hz hu,f,hu]

end Favard
#print axioms Favard.laggedSuffix_param_lip
#print axioms Favard.integrable_laggedSpaceEnergy
