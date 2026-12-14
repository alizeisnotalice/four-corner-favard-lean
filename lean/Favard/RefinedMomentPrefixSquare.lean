import Favard.RefinedMomentPrefix
import Favard.RefinedMomentKernelBin

/-! Actual transfer prefixes convert a spatial square bound into a normalized
comparison of the smoothed rates on each angular bin. -/
noncomputable section
open MeasureTheory Set Finset SchwartzMap
open scoped SchwartzMap
namespace Favard

abbrev refinedAngularRate (n : ℕ) (z : ℝ) : ℝ :=
  refinedSmoothRate refinedChosenTest n (refinedSlope z)

theorem refinedAngularRate_continuousOn {a : ℝ} (ha : 1/3 < a) (n : ℕ) :
    ContinuousOn (refinedAngularRate n) (Icc a (1/2)) := by
  apply (refinedSmoothRate_continuousOn refinedChosenTest n).comp
  · apply continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    intro z hz
    change 1-z ≠ 0
    linarith only [hz.2]
  · intro z hz
    exact (by norm_num : (-1:ℝ) < 1/2).trans_le
      (refinedSlope_band (ha.le.trans hz.1) hz.2).1

theorem refinedAngularRate_comparable {a : ℝ} (ha : 1/3 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) {z : ℝ}, a ≤ z → z ≤ 1/2 →
      triangleKernel k z ≤ C*refinedAngularRate k z ∧
        refinedAngularRate k z ≤ C*triangleKernel k z := by
  let η := 3*a-1
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C,hC,h⟩ := refinedChosenRate_comparable hη
  refine ⟨C,hC,?_⟩
  intro k z h₁ h₂
  let t := refinedSlope z
  have hband := refinedSlope_band (ha.le.trans h₁) h₂
  have hshift : 1+η ≤ normShift t := by dsimp [t,η]; rw [refinedSlope_shift (by linarith)]; linarith
  rw [← refinedSlope_triangle (ha.le.trans h₁) h₂]
  exact h hband.1 hband.2 hshift k

theorem refinedAngularRate_pos {a z : ℝ} (ha : 1/3 < a) (h₁ : a ≤ z) (h₂ : z ≤ 1/2) (k : ℕ) :
    0 < refinedAngularRate k z := by
  obtain ⟨C,hC,h⟩ := refinedAngularRate_comparable ha
  have hD := (mul_pos (show 0 < (3*a-1)/2 by linarith) (by positivity)).trans_le
    (refinedTriangle_floor k ha h₁ h₂)
  exact pos_of_mul_pos_right (hD.trans_le (h k h₁ h₂).1) (zero_le_one.trans hC)

private theorem refinedChosenProfile_far (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 2 ≤ |x|) :
    |refinedSmoothProfile refinedChosenTest k t x| ≤
      (SchwartzMap.seminorm ℝ 5 0 refinedChosenProfile)*(1/256:ℝ)^k := by
  let C := SchwartzMap.seminorm ℝ 5 0 refinedChosenProfile
  have hψ (y : ℝ) (hy : 1 ≤ |y|) : |refinedChosenTest y| ≤ C*|y|^(-(5:ℝ)) := by
    rw [Real.rpow_neg (zero_le_one.trans hy),show (5:ℝ) = ((5:ℕ):ℝ) by rfl,Real.rpow_natCast,← div_eq_mul_inv]
    exact refinedChosenProfile_tail 5 (abs_pos.mp (zero_lt_one.trans_le hy))
  have h := refinedSmoothProfile_tail refinedChosenTest k ht zero_lt_one
    (show 0 ≤ C from apply_nonneg _ _) (by norm_num : (0:ℝ) ≤ 5) hψ (by norm_num; exact hx)
  refine h.trans_eq ?_
  rw [mul_one,Real.rpow_neg (by positivity : 0 ≤ (4:ℝ)^k),
    show (5:ℝ) = ((5:ℕ):ℝ) by rfl,Real.rpow_natCast,← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  rw [show (1/256:ℝ)=(4:ℝ)/1024 by norm_num,div_pow]
  ring

private theorem refinedAngularIncrement_far (b : ℕ) {z x : ℝ} (hz : 1/3 ≤ z) (hz' : z ≤ 1/2)
    (hx : 2 ≤ |x|) :
    |refinedAngularIncrement refinedChosenTest b z x| ≤
      2*(SchwartzMap.seminorm ℝ 5 0 refinedChosenProfile)*(1/256:ℝ)^b := by
  let t := refinedSlope z
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans (refinedSlope_band hz hz').1
  have h₁ := refinedChosenProfile_far (b+1) ht hx
  have h₂ := refinedChosenProfile_far b ht hx
  unfold refinedAngularIncrement
  rw [← refinedSlope_inverse (by linarith : z < 1),
    refinedAngularProfile_eq_smooth _ _ ht,refinedAngularProfile_eq_smooth _ _ ht]
  have he : (1/256:ℝ)^(b+1) ≤ (1/256:ℝ)^b :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left he (apply_nonneg _ _))
  linarith only [abs_sub (refinedSmoothProfile refinedChosenTest (b+1) t x)
    (refinedSmoothProfile refinedChosenTest b t x),h₁',h₂]

/-- Active-prefix normalization for the actual smooth-law increment. A spatial
envelope over the angular cell yields the cell-average normalized square up to
a geometric error of order `16^{-m}` in the relative increment. -/
theorem refinedChosenCell_square {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m b : ℕ), b ≤ m → m ≤ b+2 →
      ∀ {l r z₀ : ℝ}, a ≤ l → l ≤ r → r ≤ 1/2 → a ≤ z₀ → z₀ ≤ 1/2 →
      (∀ z ∈ Ioc l r, |z-z₀| ≤ kernelScale m) →
      ∀ {G : ℝ → ℝ}, Integrable G → (∀ x, 0 ≤ G x) →
      (∀ z ∈ Ioc l r, ∀ x, (refinedAngularIncrement refinedChosenTest b z x)^2 ≤ G x) →
      refinedTest (volume.restrict (Ioc l r))
        (fun z => smoothX refinedAngularRate (m+b) m z^2)
        (C*(kernelScale m*(∫ x, G x)+(r-l)*(1/256:ℝ)^m)) := by
  obtain ⟨A,hA,hPrefix⟩ := refinedWidePrefixMass_bound ha ha'
  obtain ⟨U,hU,hRate⟩ := refinedAngularRate_comparable ha
  let T := SchwartzMap.seminorm ℝ 5 0 refinedChosenProfile
  let F := (3*a-1)/2
  let E₀ := 256^2*T*A*U/(2*F)
  let C := max 1 (2*(A^2*U)^2+2*E₀^2)
  have hF : 0 < F := by dsimp [F]; linarith
  have hT : 0 ≤ T := apply_nonneg _ _
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  refine ⟨C,le_max_left _ _,?_⟩
  intro m b hbm hmb l r z₀ hal hlr hr hz₀ hz₀' hcell G hG hG₀ hEnv
  classical
  let W := DifferenceWord m × DifferenceWord m
  let Φ := fun p : W => refinedPrefixArgument p
  let w : ℝ := (1/4:ℝ)^(m+1)
  let I := (Finset.univ : Finset W).filter (fun p => ∃ z ∈ Ioc l r, |Φ p z| ≤ 2)
  let H := refinedAngularIncrement refinedChosenTest b
  let M := A*triangleKernel m z₀
  let D := triangleKernel m z₀/(A*U)
  let E := ((4:ℝ)^m/4)*(2*T*(1/256:ℝ)^b)
  let S := 4/kernelScale m
  let d := refinedAngularRate m
  let e := fun z => ∑ p ∈ (Finset.univ : Finset W) \ I, w*H z (Φ p z)
  have hD₀ : 0 < triangleKernel m z₀ := (mul_pos hF (by positivity)).trans_le (refinedTriangle_floor m ha hz₀ hz₀')
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hS : 0 < S := div_pos (by norm_num) (kernelScale_pos m)
  have hW : ∑ p ∈ I, w ≤ M := by
    have hpoint (p : W) (hp : p ∈ I) : refinedPrefixStrip 10 (Φ p z₀) = 1 := by
      obtain ⟨z,hz,hx⟩ := (Finset.mem_filter.mp hp).2
      have hh := abs_add_le (Φ p z) (-(Φ p z-Φ p z₀))
      rw [show Φ p z + -(Φ p z-Φ p z₀) = Φ p z₀ by ring,abs_neg] at hh
      have hs := refinedPrefixArgument_close p (hcell z hz)
      exact ite_eq_left (by change |refinedPrefixArgument p z₀| ≤ 10; linarith only [hh,hx,hs])
    calc
      _ = ∑ p ∈ I, w*refinedPrefixStrip 10 (Φ p z₀) := by
        apply sum_congr rfl
        intro p hp; rw [hpoint p hp,mul_one]
      _ ≤ ∑ p : W, w*refinedPrefixStrip 10 (Φ p z₀) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro p _ _
        apply mul_nonneg (by positivity)
        unfold refinedPrefixStrip; split <;> norm_num
      _ ≤ _ := by rw [← mul_sum]; exact hPrefix m hz₀ hz₀'
  have hLower (z : ℝ) (hz : z ∈ Ioc l r) : D ≤ d z := by
    have hzl : a ≤ z := hal.trans hz.1.le
    have hzr : z ≤ 1/2 := hz.2.trans hr
    have hpt : triangleKernel m z₀ ≤ A*triangleKernel m z := by
      rw [triangleKernel_eq_transfer,refined_transfer_iterate_prefixes]
      apply le_trans _ (hPrefix m hzl hzr)
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
      by_cases h : |refinedPrefixArgument p z₀| ≤ 1
      · have hh := abs_add_le (refinedPrefixArgument p z₀)
          (-(refinedPrefixArgument p z₀-refinedPrefixArgument p z))
        rw [show refinedPrefixArgument p z₀+ -(refinedPrefixArgument p z₀-refinedPrefixArgument p z) =
          refinedPrefixArgument p z by ring,abs_neg] at hh
        have hs := refinedPrefixArgument_close p (z := z₀) (w := z) (by simpa only [abs_sub_comm] using hcell z hz)
        have hp : |refinedPrefixArgument p z| ≤ 10 := by linarith only [hh,h,hs]
        simp only [refinedPrefixStrip,ite_eq_left hp,tent]
        exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
      · rw [tent,max_eq_right (by linarith [lt_of_not_ge h])]
        unfold refinedPrefixStrip; split <;> norm_num
    apply (div_le_iff₀ (by positivity : 0 < A*U)).mpr
    exact hpt.trans (by
      have hh := mul_le_mul_of_nonneg_left (hRate m hzl hzr).1 hA₀.le
      simpa [d,mul_assoc,mul_comm,mul_left_comm] using hh)
  have hWeight : w*(Fintype.card W:ℝ) = (4:ℝ)^m/4 := by
    dsimp [w,W,DifferenceWord,DifferenceDigit]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ,div_pow,one_pow]
    have hh : (2:ℝ)*2=4 := by norm_num
    rw [hh]
    field_simp
  have hRem (z : ℝ) (hz : z ∈ Ioc l r) : |e z| ≤ E := by
    have hzl : 1/3 ≤ z := ha.le.trans (hal.trans hz.1.le)
    have hzr : z ≤ 1/2 := hz.2.trans hr
    calc
      _ ≤ ∑ p ∈ (Finset.univ : Finset W) \ I, |w*H z (Φ p z)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le ((Finset.univ : Finset W) \ I) (fun p => w*H z (Φ p z))
      _ ≤ ∑ _p : W, w*(2*T*(1/256:ℝ)^b) := by
        refine (sum_le_sum (fun p hp => ?_)).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
        have hn : p ∉ I := (Finset.mem_sdiff.mp hp).2
        have hx : 2 ≤ |Φ p z| := by
          by_contra! hf
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hf.le⟩)
        rw [abs_mul,abs_of_nonneg (by dsimp [w]; positivity)]
        exact mul_le_mul_of_nonneg_left (refinedAngularIncrement_far b hzl hzr hx) (by positivity)
      _ = (w*(Fintype.card W:ℝ))*(2*T*(1/256:ℝ)^b) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        ring
      _ = _ := by rw [hWeight]
  let X := fun z => (refinedAngularRate (m+b+1) z-refinedAngularRate (m+b) z)/d z
  have hXcont : ContinuousOn X (Icc l r) := by
    have hsub : Icc l r ⊆ Icc a (1/2) := Icc_subset_Icc hal hr
    have hh n := (refinedAngularRate_continuousOn ha n).mono hsub
    exact ((hh _).sub (hh _)).div (hh _) (fun z hz => (refinedAngularRate_pos ha
      (hsub hz).1 (hsub hz).2 _).ne')
  have hX : AEMeasurable X (volume.restrict (Ioc l r)) :=
    (hXcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hDecomp (z : ℝ) (hz : z ∈ Ioc l r) :
      X z = ((∑ p ∈ I, w*H z (Φ p z))+e z)/d z := by
    have hzl : 1/3 ≤ z := ha.le.trans (hal.trans hz.1.le)
    have hzr : z ≤ 1/2 := hz.2.trans hr
    have ht := (by norm_num : (0:ℝ) ≤ 1/2).trans (refinedSlope_band hzl hzr).1
    have hEq (x : ℝ) (i : ℕ) : refinedAngularProfile refinedChosenTest i z x =
        refinedSmoothProfile refinedChosenTest i (refinedSlope z) x := by
      calc
        _ = refinedAngularProfile refinedChosenTest i (refinedSlope z/(1+refinedSlope z)) x :=
          congrArg (fun zz => refinedAngularProfile refinedChosenTest i zz x)
            (refinedSlope_inverse (by linarith : z < 1)).symm
        _ = _ := refinedAngularProfile_eq_smooth _ _ ht _
    unfold X
    rw [show m+b+1=m+(b+1) by omega]
    change (refinedSmoothRate _ _ _ - refinedSmoothRate _ _ _)/d z = _
    rw [refinedSmoothRate_prefixes _ m (b+1) hzl hzr,refinedSmoothRate_prefixes _ m b hzl hzr]
    congr 1
    change w*(∑ p : W, _)-w*(∑ p : W, _) = _
    rw [← mul_sub,← sum_sub_distrib,mul_sum]
    simp only [e,H,Φ,refinedAngularIncrement,hEq]
    let F : W → ℝ := fun p => w*(refinedSmoothProfile refinedChosenTest (b+1) (refinedSlope z)
      (refinedPrefixArgument p z)-refinedSmoothProfile refinedChosenTest b (refinedSlope z)
      (refinedPrefixArgument p z))
    change (∑ p : W, F p) = (∑ p ∈ I, F p)+(∑ p ∈ (Finset.univ : Finset W) \ I, F p)
    exact (Finset.sum_sdiff (f := F) (subset_univ I)).symm.trans (add_comm _ _)
  have hTest := refined_active_prefix_bin_square I hlr hD hM hE hS
    (fun _ => w) (fun p => -(kernelA p.1+kernelB p.2)/kernelScale m)
    (fun p => kernelA p.1/kernelScale m) (fun _ _ => by positivity) hW
    (fun p _ => (refinedPrefixArgument_slope p).1) hG hG₀ hX
    (fun z hz => ⟨hLower z hz,hRem z hz,
      by simpa only [← refinedPrefixArgument_affine] using hDecomp z hz,
      fun _ _ => hEnv z hz _⟩)
  have hSq (z : ℝ) : smoothX refinedAngularRate (m+b) m z^2 = X z^2 := by
    simp [smoothX,X,d,div_pow,sq_abs]
  have hInt := hTest.2
  simp_rw [← hSq] at hInt
  refine ⟨?_,hInt.trans ?_⟩
  · simpa only [hSq] using hTest.1
  have hDfloor : (F/(A*U))*(1/3:ℝ)^m ≤ D := by
    dsimp [D]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (refinedTriangle_floor m ha hz₀ hz₀') (by positivity)
  have hScale : E/D ≤ E₀*(1/16:ℝ)^m := by
    apply (div_le_iff₀ hD).mpr
    have hp : (1/256:ℝ)^b ≤ (256:ℝ)^2*(1/256:ℝ)^m := by
      have hg := pow_le_pow_of_le_one (show 0 ≤ (1/256:ℝ) by norm_num) (by norm_num) hmb
      rw [pow_add] at hg
      have hh := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (256:ℝ)^2)
      have he : (256:ℝ)^2*((1/256:ℝ)^b*(1/256:ℝ)^2) = (1/256:ℝ)^b := by ring
      rwa [he] at hh
    have hpow : (1/64:ℝ)^m ≤ (1/48:ℝ)^m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc
      _ = (((4:ℝ)^m/4)*(2*T))*(1/256:ℝ)^b := by dsimp [E]; ring
      _ ≤ (((4:ℝ)^m/4)*(2*T))*((256:ℝ)^2*(1/256:ℝ)^m) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (256:ℝ)^2*(T/2)*(1/64:ℝ)^m := by
        rw [show (1/64:ℝ)=(4:ℝ)*(1/256) by norm_num,mul_pow]
        ring
      _ ≤ (256:ℝ)^2*(T/2)*(1/48:ℝ)^m := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (E₀*(1/16:ℝ)^m)*((F/(A*U))*(1/3:ℝ)^m) := by
        dsimp [E₀]
        rw [show (1/48:ℝ)=(1/16:ℝ)*(1/3) by norm_num,mul_pow]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDfloor (by positivity)
  have hSqE : (E/D)^2 ≤ E₀^2*(1/256:ℝ)^m := by
    have h := pow_le_pow_left₀ (div_nonneg hE hD.le) hScale 2
    simpa only [mul_pow,pow_right_comm (1/16:ℝ) m 2,
      show (1/16:ℝ)^2=1/256 by norm_num] using h
  have he : M/D = A^2*U := by dsimp [M,D]; field_simp [hD₀.ne']
  have hs : S⁻¹ = kernelScale m/4 := by dsimp [S]; rw [inv_div]
  rw [he,hs]
  have hL : 0 ≤ r-l := sub_nonneg.mpr hlr
  have hIn : 0 ≤ ∫ x, G x := integral_nonneg hG₀
  have hkm := (kernelScale_pos m).le
  have hError := mul_le_mul_of_nonneg_right hSqE (show 0 ≤ 2*(r-l) by positivity)
  have hC : 2*(A^2*U)^2+2*E₀^2 ≤ C := le_max_right _ _
  let P := kernelScale m*(∫ x, G x)
  let Q := (r-l)*(1/256:ℝ)^m
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR₁ := mul_le_mul_of_nonneg_right (show 2*(A^2*U)^2 ≤ C by linarith [sq_nonneg E₀]) hP
  have hR₂ := mul_le_mul_of_nonneg_right (show 2*E₀^2 ≤ C by nlinarith [sq_nonneg (A^2*U)]) hQ
  have hterm₁ : 2*(A^2*U)^2*(kernelScale m/4*(∫ x, G x)) ≤ 2*(A^2*U)^2*P := by
    have hh : kernelScale m/4*(∫ x, G x) ≤ P := by
      exact mul_le_mul_of_nonneg_right (div_le_self hkm (by norm_num)) hIn
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hterm₂ : 2*(E/D)^2*(r-l) ≤ 2*E₀^2*Q := by
    dsimp [Q]
    calc
      _ = (E/D)^2*(2*(r-l)) := by ring
      _ ≤ _ := hError.trans_eq (by ring)
  exact (add_le_add (hterm₁.trans hR₁) (hterm₂.trans hR₂)).trans_eq (mul_add _ _ _).symm

end Favard
