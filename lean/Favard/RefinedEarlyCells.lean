import Favard.RefinedInverseLocal

/-! Combining the spectral square bound on each cell with the short
inverse mean from the spatial certificate. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

private theorem refined_slope_cells_measure (x : ℕ → ℝ) (hx : Monotone x) (N : ℕ) :
    volume.restrict (Ioc (x 0) (x N)) = ∑ j ∈ range N, volume.restrict (Ioc (x j) (x (j+1))) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [sum_range_succ, ← hN, ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le N)) (hx (Nat.le_succ N))]

/-- Two-sided rate oscillation controls the early Hölder weight when its
spectral parameter is constant within a cell. -/
private theorem refined_early_weight_compare {d : ℕ → ℝ → ℝ} {i m : ℕ} {x t H r : ℝ}
    (hH : 0 < H) (hx : ∀ j, 0 < d j x) (ht : ∀ j, 0 < d j t) (hr : 0 < r)
    (hi : d i t ≤ H*d i x) (hm : d m x ≤ H*d m t) (hm' : d m t ≤ H*d m x) :
    refinedWeight (smoothQ d i m t) (d m t) r ≤
      (H^2*H^(refinedH/3))*refinedWeight (smoothQ d i m x) (d m x) r := by
  have hq : smoothQ d i m t ≤ H^2*smoothQ d i m x := by
    unfold smoothQ
    calc
      _ ≤ (H*d i x)/d m t := div_le_div_of_nonneg_right hi (ht m).le
      _ = (H^2*d i x)/(H*d m t) := by field_simp [hH.ne',(ht m).ne']
      _ ≤ (H^2*d i x)/d m x := div_le_div_of_nonneg_left (by positivity [hx i]) (hx _) hm
      _ = _ := by ring
  have hpow := Real.rpow_le_rpow (ht m).le hm' (by norm_num [refinedH] : 0 ≤ refinedH/3)
  rw [Real.mul_rpow hH.le (hx m).le] at hpow
  unfold refinedWeight
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hq hpow (Real.rpow_nonneg (ht m).le _)
    (mul_nonneg (sq_nonneg _) (div_nonneg (hx i).le (hx m).le)))
    (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

private theorem refined_early_weight_pos {d : ℕ → ℝ → ℝ} {t r : ℝ} (ht : ∀ j, 0 < d j t)
    (hr : 0 < r) (i m : ℕ) : 0 < refinedWeight (smoothQ d i m t) (d m t) r := by
  exact mul_pos (mul_pos (div_pos (ht i) (ht m)) (Real.rpow_pos_of_pos (ht m) _)) (Real.rpow_pos_of_pos hr _)

/-- Equation (6) in the original slope measure gives the early test after
adding the short inverse mean on each cell. The cell grid is supplied by
the spectral application and has both upper and lower width bounds. -/
theorem refined_localEarly_of_cells {a b U : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b) :
    ∃ A ≥ (32:ℝ), ∀ V S : ℝ, 0 ≤ V → 0 ≤ S → ∃ C ≥ 0,
      ∀ {k i : ℕ}, 1 ≤ k → i ≤ (k+2)/2 → ∀ {N : ℕ} {x : ℕ → ℝ},
      x 0=a → x N=b → Monotone x →
      (∀ j<N, x (j+1)/(1+x (j+1))-x j/(1+x j) ≤ kernelScale ((k+2)/2)/A) →
      (∀ j<N, kernelScale ((k+2)/2) ≤ V*(x (j+1)-x j)) →
      ∀ (R : ℝ → ℝ), refinedTest (volume.restrict (Ioc a b)) (fun t => R t/refinedTau^((k+2)/2)) S →
      (∀ j<N, ∃ r > 0, (∀ t ∈ Ioc (x j) (x (j+1)), R t = r) ∧
        refinedTest (volume.restrict (Ioc (x j) (x (j+1))))
          (fun t => smoothX d k ((k+2)/2) t^2/(d ((k+2)/2) t^(1/3:ℝ)*r^(2/3:ℝ)))
          (S*(x (j+1)-x j))) →
      refinedLocalEarlyTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) C := by
  obtain ⟨A,hA,K,hK,hShort⟩ := refined_short_slope_cell ha hab hb hU hd hc hsp
  obtain ⟨H,hH,hOsc⟩ := refined_smooth_slope_cell_oscillation ha hab hb hU hc
  let B := H^2*H^(refinedH/3)
  have hB : 0 < B := by dsimp [B]; positivity [zero_lt_one.trans_le hH]
  have hP (t : ℝ) (ht : t ∈ Icc a b) (j : ℕ) : 0 < d j t :=
    pos_of_mul_pos_right ((energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).trans_le
      (hc t ht j).1) (zero_le_one.trans hU)
  refine ⟨A,hA,?_⟩
  intro V S hV hS
  let C := S + B^2*(S+K*V)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k i hk hi N x h₀ hN hx hwidth hwidth_low R hR hcell
  let m := (k+2)/2
  let n := k+1
  let μ := volume.restrict (Ioc a b)
  let I (j : ℕ) := Ioc (x j) (x (j+1))
  let ν (j : ℕ) := volume.restrict (I j)
  have part : μ = ∑ j ∈ range N, ν j := by
    simpa only [h₀,hN,μ,ν,I] using refined_slope_cells_measure x hx N
  let W (t : ℝ) := refinedWeight (smoothQ d i m t) (d m t) (R t)
  let F (t : ℝ) := smoothX d k m t^2/(d m t^(1/3:ℝ)*R t^(2/3:ℝ)) +
    (smoothQ d m n t)^refinedP/refinedRho^m
  have hmn : m ≤ n := by dsimp [m,n]; omega
  have hnm : n ≤ 2*m := by dsimp [m,n]; omega
  have hρ : 1 ≤ refinedRho := by norm_num [refinedRho]
  have hρm : 0 < refinedRho^m := by positivity
  have localData (j : ℕ) (hj : j ∈ range N) :
      Integrable W (ν j) ∧ Integrable F (ν j) ∧ (∀ᵐ t ∂ν j, 0 < R t) ∧
      (∃ q ≥ 0, (∀ᵐ t ∂ν j, 0 ≤ F t ∧ q ≤ W t ∧ W t ≤ B^2*q) ∧
        (∫ t,F t ∂ν j) ≤ (S+K*V)*(ν j).real univ) := by
    have hj' := mem_range.mp hj
    have hxj : a ≤ x j := h₀ ▸ hx (Nat.zero_le j)
    have hxj' : x (j+1) ≤ b := hN ▸ hx (Nat.succ_le_of_lt hj')
    have hxy := hx (Nat.le_succ j)
    have hsub : Icc (x j) (x (j+1)) ⊆ Icc a b := Icc_subset_Icc hxj hxj'
    have hl : x j ∈ Icc a b := hsub (left_mem_Icc.mpr hxy)
    obtain ⟨r,hr,hrEq,hSq⟩ := hcell j hj'
    have hrt : R =ᵐ[ν j] fun _ => r :=
      (ae_restrict_mem (μ := volume) (s := I j) measurableSet_Ioc).mono hrEq
    let W' (t : ℝ) := refinedWeight (smoothQ d i m t) (d m t) r
    let F' (t : ℝ) := smoothX d k m t^2/(d m t^(1/3:ℝ)*r^(2/3:ℝ)) +
      (smoothQ d m n t)^refinedP/refinedRho^m
    have hW' : ContinuousOn W' (Icc a b) :=
      ((((hd i).div (hd m) (fun t ht => (hP t ht m).ne')).mul
        ((hd m).rpow_const (fun _ _ => Or.inr (by norm_num [refinedH])))).mul continuousOn_const)
    have hw : Integrable W (ν j) := by
      have hI := ((hW'.mono hsub).intervalIntegrable_of_Icc (μ := volume) hxy).1
      apply hI.congr
      exact hrt.mono fun t ht => by dsimp [W',W]; rw [ht]
    obtain ⟨hI,hBnd⟩ := hShort hmn hnm hxj hxy hxj' (hwidth j hj')
    have hShortI : Integrable (fun t => (smoothQ d m n t)^refinedP/refinedRho^m) (ν j) := hI.div_const _
    have hShortB : (∫ t,(smoothQ d m n t)^refinedP/refinedRho^m ∂ν j) ≤ K*V*(x (j+1)-x j) := by
      rw [integral_div,div_le_iff₀ hρm]
      have hp := pow_le_pow_right₀ hρ (show n-m ≤ m by omega)
      refine hBnd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hwidth_low j hj') hK) hp
        (by positivity) (by positivity [sub_nonneg.mpr hxy])).trans_eq ?_)
      ring
    have hf' : Integrable F' (ν j) := hSq.1.add hShortI
    have hf_eq : F' =ᵐ[ν j] F := hrt.mono fun t ht => by dsimp [F',F]; rw [ht]
    have hf := hf'.congr hf_eq
    refine ⟨hw,hf,hrt.mono (fun t ht => by simpa only [ht] using hr),?_⟩
    let q := W' (x j)/B
    have hq : 0 ≤ q := div_nonneg (refined_early_weight_pos (hP (x j) hl) hr i m).le hB.le
    refine ⟨q,hq,?_,?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (s := I j) measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc a b := hsub (Ioc_subset_Icc_self ht)
      have hz := compact_slope_image_mem (by linarith : 0 ≤ x j) (Ioc_subset_Icc_self ht)
      have hgap : |t/(1+t)-x j/(1+x j)| ≤ kernelScale m/32 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
        exact (sub_le_sub_right hz.2 _).trans ((hwidth j hj').trans
          (div_le_div_of_nonneg_left (kernelScale_pos _).le (by norm_num) hA))
      have hgap' : |x j/(1+x j)-t/(1+t)| ≤ kernelScale m/32 := by rwa [abs_sub_comm]
      have hosc' (j' : ℕ) (hj' : j' ≤ m) := hOsc hj' t ht' (x j) hl hgap
      have hosc'' (j' : ℕ) (hj' : j' ≤ m) := hOsc hj' (x j) hl t ht' hgap'
      have hle := refined_early_weight_compare (zero_lt_one.trans_le hH) (hP _ hl) (hP _ ht') hr
        (hosc' i hi) (hosc'' m le_rfl) (hosc' m le_rfl)
      have hge := refined_early_weight_compare (zero_lt_one.trans_le hH) (hP _ ht') (hP _ hl) hr
        (hosc'' i hi) (hosc' m le_rfl) (hosc'' m le_rfl)
      change 0 ≤ F t ∧ q ≤ W t ∧ W t ≤ B^2*q
      have hWt : W t = W' t := by simp only [W,W',hrEq t ht]
      rw [hWt]
      refine ⟨?_,(div_le_iff₀ hB).mpr (by simpa only [W',B,mul_comm] using hge),hle.trans_eq ?_⟩
      · dsimp [F]
        rw [hrEq t ht]
        exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity [(hP t ht' m).le]))
          (div_nonneg (Real.rpow_nonneg (div_nonneg (hP t ht' m).le (hP t ht' n).le) _) hρm.le)
      · change B*W' (x j) = B^2*(W' (x j)/B)
        field_simp [hB.ne']
    · rw [← integral_congr_ae hf_eq, show (ν j).real univ = x (j+1)-x j by
        change (volume.restrict (I j)).real univ = _
        rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hxy]]
      have he := integral_add (μ := ν j) hSq.1 hShortI
      change (∫ t, F' t ∂ν j) ≤ _
      exact he.le.trans ((add_le_add hSq.2 hShortB).trans_eq (by ring))
  have hWi : Integrable W μ := by
    rw [part, integrable_finsetSum_measure]
    exact fun j hj => (localData j hj).1
  have hFi : Integrable F μ := by
    rw [part, integrable_finsetSum_measure]
    exact fun j hj => (localData j hj).2.1
  have hRp : ∀ᵐ t ∂μ, 0 < R t := by
    rw [part, ae_finsetSum_measure_iff]
    exact fun j hj => (localData j hj).2.2.1
  have hWnn : 0 ≤ ∫ t, W t ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hRp, ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t hr ht
    exact (refined_early_weight_pos (hP t (Ioc_subset_Icc_self ht)) hr i m).le
  have hWeighted := refined_weighted_bin_test ν part (show 0 ≤ S+K*V by positivity)
    (sq_nonneg B) hWi hFi (fun j hj => (localData j hj).2.2.2)
  have hBound : B^2*(S+K*V) ≤ C := by dsimp [C]; linarith
  have hBudget : S ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  exact ⟨R,hRp,hWi,⟨hWeighted.1,hWeighted.2.trans (mul_le_mul_of_nonneg_right hBound hWnn)⟩,
    ⟨hR.1,hR.2.trans hBudget⟩⟩

/-- Encode the fixed parameters of the disjoint slope cells as one function. -/
def refinedCellParameter (N : ℕ) (x r : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range N, (Ioc (x j) (x (j+1))).indicator (fun _ => r j) t

theorem refinedCellParameter_eq {N j : ℕ} {x r : ℕ → ℝ} (hx : Monotone x) (hj : j<N)
    {t : ℝ} (ht : t ∈ Ioc (x j) (x (j+1))) : refinedCellParameter N x r t = r j := by
  classical
  unfold refinedCellParameter
  rw [sum_eq_single j]
  · exact indicator_of_mem ht _
  · intro l _ hl
    apply indicator_of_notMem
    intro h
    rcases lt_or_gt_of_ne hl with hlj | hjl
    · exact (not_lt_of_ge (h.2.trans (hx (Nat.succ_le_of_lt hlj)))) ht.1
    · exact (not_lt_of_ge (ht.2.trans (hx (Nat.succ_le_of_lt hjl)))) h.1
  · exact fun h => False.elim (h (mem_range.mpr hj))

/-- A bound for the sum of the constant parameters gives the exact angular
budget used in the early test. -/
theorem refinedCellParameter_budget {N : ℕ} {x r : ℕ → ℝ} (hx : Monotone x)
    {s C : ℝ} (hs : 0 < s) (h : (∑ j ∈ range N, (x (j+1)-x j)*r j) ≤ C*s) :
    refinedTest (volume.restrict (Ioc (x 0) (x N))) (fun t => refinedCellParameter N x r t/s) C := by
  let ν (j : ℕ) := volume.restrict (Ioc (x j) (x (j+1)))
  let R := refinedCellParameter N x r
  have he (j : ℕ) (hj : j ∈ range N) : (fun _ : ℝ => r j) =ᵐ[ν j] R :=
    (ae_restrict_mem (μ := volume) (s := Ioc (x j) (x (j+1))) measurableSet_Ioc).mono
      (fun _ ht => (refinedCellParameter_eq hx (mem_range.mp hj) ht).symm)
  have hi (j : ℕ) (hj : j ∈ range N) : Integrable R (ν j) := (integrable_const (r j)).congr (he j hj)
  have hmass (j : ℕ) : (ν j).real univ = x (j+1)-x j := by
    change (volume.restrict (Ioc (x j) (x (j+1)))).real univ = _
    rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le (hx (Nat.le_succ j))]
  rw [refinedTest,refined_slope_cells_measure x hx N]
  change Integrable (fun t => R t/s) (∑ j ∈ range N, ν j) ∧ (∫ t, R t/s ∂(∑ j ∈ range N, ν j)) ≤ C
  refine ⟨(integrable_finsetSum_measure.mpr hi).div_const _, ?_⟩
  rw [integral_div,div_le_iff₀ hs,integral_finsetSum_measure hi]
  apply le_trans _ h
  apply sum_le_sum
  intro j hj
  rw [← integral_congr_ae (he j hj),integral_const,smul_eq_mul,hmass]

end Favard
#print axioms Favard.refined_localEarly_of_cells
#print axioms Favard.refinedCellParameter_budget
