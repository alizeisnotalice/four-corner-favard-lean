import Favard.RefinedInverseLocal

/-! Sum the local spectral squares using the two whole-window mass bounds. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

private theorem refined_cell_holder {ι : Type*} (s : Finset ι) (D R : ι → ℝ)
    (hD : ∀ i ∈ s, 0 ≤ D i) (hR : ∀ i ∈ s, 0 ≤ R i) :
    (∑ i ∈ s, (D i)^(1/3:ℝ)*(R i)^(2/3:ℝ)) ≤
      (∑ i ∈ s, D i)^(1/3:ℝ)*(∑ i ∈ s, R i)^(2/3:ℝ) := by
  have hP : Real.HolderConjugate (3:ℝ) (3/2) := Real.holderConjugate_iff.mpr (by constructor <;> norm_num)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := fun i => D i^(1/3:ℝ))
    (g := fun i => R i^(2/3:ℝ)) hP (fun i hi => Real.rpow_nonneg (hD i hi) _)
      (fun i hi => Real.rpow_nonneg (hR i hi) _)
  have h₁ : (∑ i ∈ s, (D i^(1/3:ℝ))^(3:ℝ)) = ∑ i ∈ s, D i := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hD i hi)]
    norm_num
  have h₂ : (∑ i ∈ s, (R i^(2/3:ℝ))^(3/2:ℝ)) = ∑ i ∈ s, R i := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hR i hi)]
    norm_num
  rw [h₁,h₂] at h
  convert h using 1; norm_num

/-- Uniform whole-window square from angular cell tests at the same spectral
power, no separate square-spectrum estimate at another exponent. -/
theorem refined_late_square_in_angle {a c H M Q : ℝ} (hac : a<c) (hH : 1≤H) (hM : 0≤M) (hQ : 0≤Q)
    {d : ℕ → ℝ → ℝ} (hd : ∀ n, ContinuousOn (d n) (Icc a c))
    (hpos : ∀ z ∈ Icc a c, ∀ n, 0<d n z)
    (hosc : ∀ n, ∀ z ∈ Icc a c, ∀ y ∈ Icc a c, |z-y|≤kernelScale n → d n z ≤ H*d n y)
    (hMass : ∀ n, (∫ z in Ioc a c, d n z) ≤ M)
    (B : ℕ → ℝ → ℝ) (hB₀ : ∀ n z, 0≤B n z)
    (hB : ∀ n, refinedTest volume (B n) (Q*refinedTau^n))
    (hNear : ∀ n, ∀ {z y : ℝ}, |(4:ℝ)^n*(z-y)|≤1 → B n y ≤ 16*B n z)
    (hCell : ∀ V : ℝ, 0≤V → ∃ C ≥ 0, ∀ (b m : ℕ), b≤m → m≤b+2 → ∀ {l r : ℝ},
      a≤l → l≤r → r≤c → r-l≤kernelScale m → kernelScale m≤V*(r-l) →
      refinedTest (volume.restrict (Ioc l r))
        (fun z => smoothX d (m+b) m z^2/(d m z^(1/3:ℝ)*(refinedTau^m+B b l)^(2/3:ℝ))) (C*(r-l))) :
    ∃ C ≥ 0, ∀ k : ℕ, 1≤k → refinedTest (volume.restrict (Ioc a c))
      (fun z => smoothX d k ((k+2)/2) z^2)
      (C*(refinedTau^(2/3:ℝ))^((k+2)/2)) := by
  let V := 1+1/(c-a)
  have hV : 0≤V := by dsimp [V]; positivity [sub_pos.mpr hac]
  obtain ⟨S,hS,hCell⟩ := hCell V hV
  have hH₀ := zero_le_one.trans hH
  have hτ : 0 < refinedTau := by norm_num [refinedTau]
  have hτ₁ : refinedTau ≤ 1 := by norm_num [refinedTau]
  let W := c-a+16*Q/refinedTau^2
  have hW : 0 ≤ W := by dsimp [W]; positivity [sub_pos.mpr hac]
  let C := S*(H^2*M)^(1/3:ℝ)*W^(2/3:ℝ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro k hk
  let m := (k+2)/2
  let b := k-m
  have hbm : b≤m := by dsimp [b,m]; omega
  have hmb : m≤b+2 := by dsimp [b,m]; omega
  have hsum : m+b=k := by dsimp [b,m]; omega
  let X (z : ℝ) := smoothX d k m z^2
  have hX : ContinuousOn X (Icc a c) :=
    (((((hd (k+1)).sub (hd k)).abs).div (hd m) (fun z hz => (hpos z hz m).ne')).pow 2)
  have hXi := (hX.intervalIntegrable_of_Icc (μ := volume) hac.le).1
  refine ⟨hXi,?_⟩
  have hδ := kernelScale_pos m
  have hδ₁ : kernelScale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨N,L,x,hL,hLA,hV',h₀,hN,hx,hlen⟩ := relative_equal_bins hac hδ hδ₁ (show (0:ℝ)<1 by norm_num)
  have hwidth (j : ℕ) : x (j+1)-x j ≤ kernelScale m := by simpa only [hlen j,div_one] using hLA
  have hwidth' (j : ℕ) : kernelScale m ≤ V*(x (j+1)-x j) :=
    hlen j ▸ (div_le_iff₀ hL).mp hV'
  let ν (j : ℕ) := volume.restrict (Ioc (x j) (x (j+1)))
  let D (j : ℕ) := H*d m (x j)
  let R (j : ℕ) := refinedTau^m+B b (x j)
  let A (z : ℝ) := refinedTau^m+16*B b z
  have hsub (j : ℕ) (hj : j ∈ range N) : Icc (x j) (x (j+1)) ⊆ Icc a c :=
    Icc_subset_Icc (h₀ ▸ hx.monotone (Nat.zero_le j)) (hN ▸ hx.monotone (Nat.succ_le_of_lt (mem_range.mp hj)))
  have hcenter (j : ℕ) (hj : j ∈ range N) : x j ∈ Icc a c :=
    hsub j hj (left_mem_Icc.mpr (hx.monotone (Nat.le_succ _)))
  have hD (j : ℕ) (hj : j ∈ range N) : 0 ≤ D j := mul_nonneg hH₀ (hpos _ (hcenter j hj) m).le
  have hR (j : ℕ) : 0 < R j := add_pos_of_pos_of_nonneg (pow_pos hτ _) (hB₀ _ _)
  have hAI : IntegrableOn A (Ioc a c) := (integrable_const _).add ((hB b).1.integrableOn.const_mul _)
  have hbnd (j : ℕ) (hj : j ∈ range N) : ∫ z, X z ∂ν j ≤ S*(L*(D j^(1/3:ℝ)*R j^(2/3:ℝ))) := by
    have hxy : x j≤x (j+1) := hx.monotone (Nat.le_succ _)
    have hLhs := hCell b m hbm hmb (hcenter j hj).1 hxy
      (hsub j hj (right_mem_Icc.mpr hxy)).2 (hwidth j) (hwidth' j)
    rw [hsum,hlen j] at hLhs
    let F (z : ℝ) := X z/(d m z^(1/3:ℝ)*R j^(2/3:ℝ))
    let Y := D j^(1/3:ℝ)*R j^(2/3:ℝ)
    have hY : 0≤Y := by dsimp [Y]; positivity [hD j hj,(hR j).le]
    have hI : Integrable X (ν j) := hXi.mono_set (Ioc_subset_Ioc (hcenter j hj).1
      (hsub j hj (right_mem_Icc.mpr hxy)).2)
    have hFI : Integrable F (ν j) := hLhs.1
    have hIne := setIntegral_mono_on hI (hFI.const_mul Y) measurableSet_Ioc (fun z hz => by
      have hz' := hsub j hj (Ioc_subset_Icc_self hz)
      have hgap : |z-x j| ≤ kernelScale m := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
        exact (sub_le_sub_right hz.2 _).trans (hwidth j)
      have hdmp := hpos z hz' m
      have hden : 0<d m z^(1/3:ℝ)*R j^(2/3:ℝ) := by positivity [hdmp,hR j]
      have htop : d m z^(1/3:ℝ)*R j^(2/3:ℝ) ≤ Y :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdmp.le (hosc m z hz' (x j) (hcenter j hj) hgap)
          (by norm_num)) (Real.rpow_nonneg (hR j).le _)
      change X z ≤ Y*(X z/(d m z^(1/3:ℝ)*R j^(2/3:ℝ)))
      rw [← mul_div_assoc,le_div_iff₀ hden]
      rw [mul_comm (X z)]
      exact mul_le_mul_of_nonneg_right htop (sq_nonneg _))
    rw [integral_const_mul] at hIne
    exact hIne.trans ((mul_le_mul_of_nonneg_left hLhs.2 hY).trans_eq (by dsimp [Y]; ring))
  have hDsum : (∑ j ∈ range N, L*D j) ≤ H^2*M := by
    have hEach (j : ℕ) (hj : j ∈ range N) : L*D j ≤ H^2*∫ z, d m z ∂ν j := by
      have hxy := hx.monotone (Nat.le_succ j)
      have hI := (((hd m).mono (hsub j hj)).intervalIntegrable_of_Icc (μ := volume) hxy).1
      have h := setIntegral_mono_on (integrableOn_const (C:=D j) measure_Ioc_lt_top.ne)
        (hI.const_mul (H^2)) measurableSet_Ioc (fun z (hz : z ∈ Ioc (x j) (x (j+1))) => by
          have hgap : |x j-z| ≤ kernelScale m := by
            rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
            exact (sub_le_sub_right hz.2 _).trans (hwidth j)
          exact (mul_le_mul_of_nonneg_left (hosc m (x j) (hcenter j hj) z (hsub j hj (Ioc_subset_Icc_self hz)) hgap)
            hH₀).trans_eq (by ring))
      have he : (∫ z in Ioc (x j) (x (j+1)), H^2*d m z) =
          H^2*(∫ z in Ioc (x j) (x (j+1)), d m z) := integral_const_mul _ _
      rw [he,setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul,hlen j] at h
      exact h
    refine (sum_le_sum hEach).trans ?_
    rw [← mul_sum]
    have hdm := (hd m).integrableOn_compact (μ := volume) isCompact_Icc
    have he := relative_sum_bins h₀ hN hx.monotone hdm
    simp_rw [integral_Icc_eq_integral_Ioc] at he
    exact mul_le_mul_of_nonneg_left (he.trans_le (hMass m)) (sq_nonneg _)
  have hRsum : (∑ j ∈ range N, L*R j) ≤ W*refinedTau^m := by
    have hEach (j : ℕ) (hj : j ∈ range N) : L*R j ≤ ∫ z, A z ∂ν j := by
      have hxy := hx.monotone (Nat.le_succ j)
      have hI := hAI.mono_set (Ioc_subset_Ioc (hcenter j hj).1 (hsub j hj (right_mem_Icc.mpr hxy)).2)
      have h := setIntegral_mono_on (integrableOn_const (C:=R j) measure_Ioc_lt_top.ne) hI measurableSet_Ioc
        (fun z (hz : z ∈ Ioc (x j) (x (j+1))) => by
          change refinedTau^m+B b (x j) ≤ refinedTau^m+16*B b z
          apply add_le_add le_rfl
          apply hNear b
          rw [abs_mul,abs_of_nonneg (show 0 ≤ (4:ℝ)^b by positivity),abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
          calc
            _ ≤ (4:ℝ)^m * kernelScale m := mul_le_mul (pow_le_pow_right₀ (by norm_num) hbm)
              ((sub_le_sub_right hz.2 _).trans (hwidth j)) (sub_nonneg.mpr hz.1.le) (by positivity)
            _ = 1 := by rw [kernelScale,← mul_pow]; norm_num)
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul,hlen j] at h
      exact h
    refine (sum_le_sum hEach).trans ?_
    have hAI' : IntegrableOn A (Icc a c) := by rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    have he := relative_sum_bins h₀ hN hx.monotone hAI'
    simp_rw [integral_Icc_eq_integral_Ioc] at he
    refine he.trans_le ?_
    have hBI := (hB b).1.integrableOn (s := Ioc a c)
    have hBB : (∫ z in Ioc a c, B b z) ≤ Q*refinedTau^b :=
      ((setIntegral_le_integral (hB b).1 (Filter.Eventually.of_forall (hB₀ b))).trans (hB b).2)
    have hτb : refinedTau^b ≤ refinedTau^m/refinedTau^2 := by
      rw [le_div_iff₀ (pow_pos hτ _), ← pow_add]
      exact pow_le_pow_of_le_one hτ.le hτ₁ hmb
    change (∫ z in Ioc a c, refinedTau^m+16*B b z) ≤ _
    have hAdd := integral_add (μ := volume.restrict (Ioc a c))
      (integrable_const (refinedTau^m)) (hBI.const_mul 16)
    have hMul : (∫ z in Ioc a c, (16:ℝ)*B b z) = 16*(∫ z in Ioc a c, B b z) := integral_const_mul _ _
    rw [hAdd,hMul,setIntegral_const,Real.volume_real_Ioc_of_le hac.le,smul_eq_mul]
    calc
      _ ≤ (c-a)*refinedTau^m + 16*(Q*(refinedTau^m/refinedTau^2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBB.trans (mul_le_mul_of_nonneg_left hτb hQ)) (by norm_num))
      _ = _ := by dsimp only [W]; ring
  have hXsum := relative_sum_bins h₀ hN hx.monotone (hX.integrableOn_compact (μ := volume) isCompact_Icc)
  simp_rw [integral_Icc_eq_integral_Ioc] at hXsum
  change (∫ z in Ioc a c, X z) ≤ C*(refinedTau^(2/3:ℝ))^m
  rw [← hXsum]
  apply (sum_le_sum hbnd).trans
  rw [← mul_sum]
  have he (j : ℕ) (hj : j ∈ range N) : L*(D j^(1/3:ℝ)*R j^(2/3:ℝ)) =
      (L*D j)^(1/3:ℝ)*(L*R j)^(2/3:ℝ) := by
    rw [Real.mul_rpow hL.le (hD j hj),Real.mul_rpow hL.le (hR j).le]
    calc
      _ = (L^(1/3:ℝ)*L^(2/3:ℝ))*(D j^(1/3:ℝ)*R j^(2/3:ℝ)) := by
        rw [← Real.rpow_add hL,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
      _ = _ := by ring
  rw [sum_congr rfl he]
  have hHol := refined_cell_holder (range N) (fun j => L*D j) (fun j => L*R j)
    (fun j hj => mul_nonneg hL.le (hD j hj)) (fun j _ => mul_nonneg hL.le (hR j).le)
  apply (mul_le_mul_of_nonneg_left hHol hS).trans
  have hDpow := Real.rpow_le_rpow (sum_nonneg (fun j hj => mul_nonneg hL.le (hD j hj))) hDsum
    (by norm_num : (0:ℝ)≤1/3)
  have hRpow := Real.rpow_le_rpow (sum_nonneg (fun j (_ : j ∈ range N) => mul_nonneg hL.le (hR j).le)) hRsum
    (by norm_num : (0:ℝ)≤2/3)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hDpow hRpow (by positivity [sum_nonneg (fun j (_ : j ∈ range N) =>
    mul_nonneg hL.le (hR j).le)]) (by positivity)) hS).trans_eq ?_
  rw [Real.mul_rpow hW (pow_nonneg hτ.le _), ← Real.rpow_pow_comm hτ.le]
  dsimp [C]
  ring

end Favard
#print axioms Favard.refined_late_square_in_angle
