import Favard.RefinedStoppingAssembly

/-! Uniform local short inverse means for the angular cells used by the
weighted early stopping test. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- The short inverse integral on a normalized angular cell has a bound
at the scale of the cell, uniformly in its position and depth. -/
theorem refined_short_kernel_cell {a b ρ p : ℝ} (ha : 1/3 < a) (hb : b ≤ 1/2)
    (hp : 1 ≤ p)
    (hsp : ∀ e ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ z ∈ Set.Icc a b, ∀ n : ℕ,
      IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^p) (Set.Icc (-1+e) (1-e)) ∧
      (∫ x in Set.Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^p) ≤ C*ρ^n) :
    ∃ A ≥ (32:ℝ), ∃ K ≥ 0, ∀ {m n : ℕ}, m ≤ n → n ≤ 2*m → ∀ {x y : ℝ},
      a ≤ x → x ≤ y → y ≤ b → y-x ≤ kernelScale m/A →
      (∫ z in Set.Icc x y, (triangleKernel m z/triangleKernel n z)^p) ≤
        K*kernelScale m*ρ^(n-m) := by
  let ε := 6*a-2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let E := 384+1/ε
  have hE : 384 < E := by dsimp [E]; have := one_div_pos.mpr hε; linarith
  let e := 1/(8*E)
  have he : 0<e := by dsimp [e]; apply one_div_pos.mpr; linarith
  have he₁ : e < 1 := by dsimp [e]; rw [div_lt_one (by linarith : 0<8*E)]; linarith
  have he' : 2*e*(384+1/ε) ≤ 1/2 := by
    change 2*(1/(8*E))*E ≤ 1/2
    field_simp [show 0<E by linarith]; linarith
  obtain ⟨C,hC,hsp⟩ := hsp e ⟨he,he₁⟩
  let A := max 32 (8/e)
  let K := (2*Real.exp E*Real.exp (384+1/e))^p
  refine ⟨A,le_max_left _ _,K*C/4,by positivity,?_⟩
  intro m n hmn hnm x y hx hxy hy hlen
  have hδ := kernelScale_pos m
  have hpos (z : ℝ) (hz : z ∈ Set.Icc x y) : z ∈ Set.Icc a b :=
    ⟨hx.trans hz.1,hz.2.trans hy⟩
  have hz (z : ℝ) (h : z ∈ Set.Icc x y) : z ∈ Set.Icc (1/3:ℝ) (1/2) :=
    ⟨ha.le.trans (hpos z h).1,(hpos z h).2.trans hb⟩
  have hzε (z : ℝ) (h : z ∈ Set.Icc x y) : |3-6*z| ≤ 1-ε :=
    abs_movingStart_le_of_mem_Icc ⟨(hpos z h).1,(hpos z h).2.trans hb⟩
  have hx' : x ∈ Set.Icc x y := left_mem_Icc.mpr hxy
  have hdist (z : ℝ) (h : z ∈ Set.Icc x y) : |z-x| ≤ kernelScale m/A := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact (sub_le_sub_right h.2 _).trans hlen
  have h32 (z : ℝ) (h : z ∈ Set.Icc x y) : |z-x| ≤ kernelScale m/32 :=
    (hdist z h).trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (le_max_left _ _))
  have h8 (z : ℝ) (h : z ∈ Set.Icc x y) : |z-x| ≤ e*kernelScale m/8 := by
    have heq := (hdist z h).trans (div_le_div_of_nonneg_left hδ.le (by positivity : 0<8/e) (le_max_right _ _))
    rwa [div_div_eq_mul_div,mul_comm (kernelScale m) e] at heq
  obtain ⟨hi,hint⟩ := hsp x (hpos x hx') (n-m)
  have h := refined_inverseBin_integral m (n-m) hp (show n-m ≤ m by omega)
    measurableSet_Icc (hz x hx') hz hε (hzε x hx') hzε he he' h32 h8 hi
  rw [Nat.add_sub_of_le hmn] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hint (by change 0 ≤ K*(kernelScale m/4); positivity)).trans_eq (by ring))

/-- The short inverse integral on a slope cell, with its width measured
in the normalized coordinate. -/
theorem refined_short_slope_cell {a b U : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b) :
    ∃ A ≥ (32:ℝ), ∃ K ≥ 0, ∀ {m n : ℕ}, m ≤ n → n ≤ 2*m → ∀ {x y : ℝ},
      a ≤ x → x ≤ y → y ≤ b → y/(1+y)-x/(1+x) ≤ kernelScale m/A →
      refinedTest (volume.restrict (Ioc x y)) (fun t => (smoothQ d m n t)^refinedP)
        (K*kernelScale m*refinedRho^(n-m)) := by
  obtain ⟨ha',_,hb'⟩ := compact_slope_endpoints ha hab hb
  have hp : 1 ≤ refinedP := by norm_num [refinedP]
  obtain ⟨A,hA,K,hK,h⟩ := refined_short_kernel_cell ha' hb' hp hsp
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  refine ⟨A,hA,4*(U^2)^refinedP*K,by positivity,?_⟩
  intro m n hmn hnm x y hx hxy hy hlen
  let J := Icc (a/(1+a)) (b/(1+b))
  let I := Icc (x/(1+x)) (y/(1+y))
  have hx' : 1/2 < x := ha.trans_le hx
  have hy' : y ≤ 1 := hy.trans hb
  have hxz := (compact_slope_image_mem (by linarith : 0 ≤ a) (show x ∈ Icc a b from ⟨hx,hxy.trans hy⟩)).1
  have hyz' := (compact_slope_image_mem (by linarith : 0 ≤ a) (show y ∈ Icc a b from ⟨hx.trans hxy,hy⟩)).2
  have hxyz : x/(1+x) ≤ y/(1+y) := (compact_slope_image_mem (by linarith : 0 ≤ x)
    (show y ∈ Icc x y from ⟨hxy,le_rfl⟩)).1
  have hIdom : I ⊆ J := Icc_subset_Icc hxz hyz'
  let g (z : ℝ) := (triangleKernel m z/triangleKernel n z)^refinedP
  let ε := 6*(a/(1+a))-2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have htri (z : ℝ) (hz : z ∈ I) (j : ℕ) : 0 < triangleKernel j z :=
    triangleKernel_pos_of_interior j ⟨ha'.le.trans (hIdom hz).1,(hIdom hz).2.trans hb'⟩ hε
      (abs_movingStart_le_of_mem_Icc ⟨(hIdom hz).1,(hIdom hz).2.trans hb'⟩)
  have hG : ContinuousOn g I := ((continuous_triangleKernel m).continuousOn.div
    (continuous_triangleKernel n).continuousOn (fun z hz => (htri z hz n).ne')).rpow_const
      (fun _ _ => Or.inr (zero_le_one.trans hp))
  have hg (z : ℝ) (hz : z ∈ I) : 0≤g z := Real.rpow_nonneg (div_nonneg (htri z hz m).le (htri z hz n).le) _
  have hPos (t : ℝ) (ht : t ∈ Icc x y) (j : ℕ) : 0 < d j t := by
    have hT := energyIncrement_pos j (hx'.trans_le ht.1) (ht.2.trans hy')
    exact pos_of_mul_pos_right (hT.trans_le (hc t (Icc_subset_Icc hx hy ht) j).1) hU₀.le
  have hCont : ContinuousOn (fun t => (smoothQ d m n t)^refinedP) (Icc x y) :=
    (((hd m).mono (Icc_subset_Icc hx hy)).div ((hd n).mono (Icc_subset_Icc hx hy))
      (fun t ht => (hPos t ht n).ne')).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hp))
  refine ⟨(hCont.intervalIntegrable_of_Icc hxy).1,?_⟩
  have hF : ContinuousOn (fun t : ℝ => t/(1+t)) (Icc x y) := continuousOn_id.div
    (continuousOn_const.add continuousOn_id) (fun t ht => by
      change 1+t ≠ 0
      exact ne_of_gt (by linarith only [hx',ht.1]))
  have h' : ContinuousOn (fun t => g (t/(1+t))) (Icc x y) :=
    hG.comp hF (fun _ ht => compact_slope_image_mem (by linarith) ht)
  have hcomp (t : ℝ) (ht : t ∈ Icc x y) : (smoothQ d m n t)^refinedP ≤ (U^2)^refinedP*g (t/(1+t)) := by
    have hpt := compact_slope_image_mem (by linarith : 0 ≤ x) ht
    have hCm := (hc t (Icc_subset_Icc hx hy ht) m).2
    have hCn := (hc t (Icc_subset_Icc hx hy ht) n).1
    rw [energyIncrement_eq_triangleKernel m (hx'.le.trans ht.1) (ht.2.trans hy')] at hCm
    rw [energyIncrement_eq_triangleKernel n (hx'.le.trans ht.1) (ht.2.trans hy')] at hCn
    let z := t/(1+t)
    have hq : d m t / d n t ≤ U^2*(triangleKernel m z/triangleKernel n z) := by
      calc
        _ ≤ (U*triangleKernel m z)/d n t := div_le_div_of_nonneg_right hCm (hPos t ht n).le
        _ = (U^2*triangleKernel m z)/(U*d n t) := by field_simp [hU₀.ne',(hPos t ht n).ne']
        _ ≤ (U^2*triangleKernel m z)/triangleKernel n z :=
          div_le_div_of_nonneg_left (by positivity [htri z hpt m]) (htri z hpt n) hCn
        _ = _ := by ring
    have he := Real.rpow_le_rpow (div_nonneg (hPos t ht m).le (hPos t ht n).le) hq (zero_le_one.trans hp)
    rw [Real.mul_rpow (sq_nonneg U) (div_nonneg (htri z hpt m).le (htri z hpt n).le)] at he
    exact he
  change (∫ t in Ioc x y, (smoothQ d m n t)^refinedP) ≤ _
  rw [← integral_Icc_eq_integral_Ioc]
  have hInt := setIntegral_mono_on (hCont.integrableOn_compact (μ := volume) isCompact_Icc)
    ((h'.integrableOn_compact (μ := volume) isCompact_Icc).const_mul ((U^2)^refinedP)) measurableSet_Icc hcomp
  rw [integral_const_mul] at hInt
  refine hInt.trans ((mul_le_mul_of_nonneg_left
    ((compact_slope_integral_compare hx'.le hxy hy' hG hg).2.trans
      (mul_le_mul_of_nonneg_left (h hmn hnm hxz hxyz hyz' hlen) (by norm_num))) (by positivity)).trans_eq ?_)
  ring

/-- Original-rate comparability controls all rates up to depth m on the
same normalized angular cell. -/
theorem refined_smooth_slope_cell_oscillation {a b U : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    (hU : 1≤U) {d : ℕ → ℝ → ℝ}
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t) :
    ∃ H ≥ 1, ∀ {m j : ℕ}, j ≤ m → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x/(1+x)-y/(1+y)| ≤ kernelScale m/32 → d j x ≤ H*d j y := by
  obtain ⟨ha',_,hb'⟩ := compact_slope_endpoints ha hab hb
  let ε := 6*(a/(1+a))-2
  let E := 384+1/ε
  let H := U^2*Real.exp E
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU₀ := zero_le_one.trans hU
  have hH : 1 ≤ H := by
    dsimp [H]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) (Real.one_le_exp_iff.mpr hE)
  refine ⟨H,hH,?_⟩
  intro m j hj x hx y hy hgap
  let z := x/(1+x)
  let z' := y/(1+y)
  have hz := compact_slope_image_mem (by linarith : 0 ≤ a) hx
  have hz' := compact_slope_image_mem (by linarith : 0 ≤ a) hy
  have hzε := abs_movingStart_le_of_mem_Icc ⟨hz.1,hz.2.trans hb'⟩
  have hz'ε := abs_movingStart_le_of_mem_Icc ⟨hz'.1,hz'.2.trans hb'⟩
  have hsmall : z ∈ Icc (1/3:ℝ) (1/2) := ⟨ha'.le.trans hz.1,hz.2.trans hb'⟩
  have hsmall' : z' ∈ Icc (1/3:ℝ) (1/2) := ⟨ha'.le.trans hz'.1,hz'.2.trans hb'⟩
  have hypos := triangleKernel_pos_of_interior j hsmall' hε hz'ε
  have hK := triangleKernel_le_of_bin m j hj hsmall' hsmall hε hz'ε hzε hgap
  have hscale : 8*|z-z'|/kernelScale m ≤ 1 := (div_le_iff₀ (kernelScale_pos _)).mpr
    (by dsimp [z,z']; linarith only [hgap,kernelScale_pos m])
  have hExp : Real.exp (E*(8*|z-z'|/kernelScale m)) ≤ Real.exp E :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hE hscale)
  have hCx := (hc x hx j).2
  have hCy := (hc y hy j).1
  rw [energyIncrement_eq_triangleKernel j (ha.le.trans hx.1) (hx.2.trans hb)] at hCx
  rw [energyIncrement_eq_triangleKernel j (ha.le.trans hy.1) (hy.2.trans hb)] at hCy
  calc
    _ ≤ U*triangleKernel j z := hCx
    _ ≤ U*(Real.exp E*triangleKernel j z') := mul_le_mul_of_nonneg_left
      (hK.trans (mul_le_mul_of_nonneg_right hExp hypos.le)) hU₀
    _ ≤ U*(Real.exp E*(U*d j y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hCy (Real.exp_pos _).le) hU₀
    _ = _ := by dsimp [H]; ring

end Favard
#print axioms Favard.refined_short_kernel_cell
#print axioms Favard.refined_short_slope_cell
#print axioms Favard.refined_smooth_slope_cell_oscillation
