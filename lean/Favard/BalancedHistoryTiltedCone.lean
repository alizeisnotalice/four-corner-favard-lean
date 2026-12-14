import Favard.CorrelatedPlanarBands

/-! Cone transport and band integrals for the endpoint projection coordinate. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.CorrelatedPlanar

private theorem continuous_inner {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (a b : ℝ) : Continuous (fun x => ∫ y in a..b, G x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG a b

private theorem integral_rectangle_mono {G H : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (hH : Continuous H.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, G x y ≤ H x y) :
    (∫ x in a..b, ∫ y in c..d, G x y) ≤ ∫ x in a..b, ∫ y in c..d, H x y := by
  apply intervalIntegral.integral_mono_on hab ((continuous_inner hG c d).intervalIntegrable _ _)
    ((continuous_inner hH c d).intervalIntegrable _ _)
  intro x hx
  exact intervalIntegral.integral_mono_on hcd
    ((hG.comp (continuous_const.prodMk continuous_id) : Continuous (G x)).intervalIntegrable _ _)
    ((hH.comp (continuous_const.prodMk continuous_id) : Continuous (H x)).intervalIntegrable _ _)
    (hle x hx)

private theorem rect_integrable {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry)
    (a b c d : ℝ) : IntegrableOn G.uncurry (uIoc a b ×ˢ uIoc c d) :=
  (hG.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Cone transport for a continuous nonnegative planar integrand. Unlike
the product-band bound, this applies when the coordinates are correlated. -/
theorem endpoint_cone_integral_le {G : ℝ → ℝ → ℝ} (hG : Continuous G.uncurry) (hG₀ : ∀ u v, 0 ≤ G u v)
    {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hR : 0 < R) :
    (∫ z in a..b, ∫ s in R..4*R, G (z*s) ((1-z)*s)) ≤
      R⁻¹ * (∫ u in (0:ℝ)..4*R, ∫ v in -4*R..4*R, G u v) := by
  have hR₂ : R ≤ 4*R := by linarith
  have h₀₂ : 0 ≤ 4*R := by linarith
  have hc₁ : Continuous (Function.uncurry (fun (z s : ℝ) => G (z*s) ((1-z)*s))) :=
    hG.comp ((continuous_fst.mul continuous_snd).prodMk
      ((continuous_const.sub continuous_fst).mul continuous_snd))
  have hc₁' : Continuous (Function.uncurry (fun (s z : ℝ) => G (z*s) ((1-z)*s))) :=
    hc₁.comp continuous_swap
  have hc₂ : Continuous (Function.uncurry (fun (s u : ℝ) => G u (s-u))) :=
    hG.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  have hc₂' : Continuous (Function.uncurry (fun (u s : ℝ) => G u (s-u))) :=
    hc₂.comp continuous_swap
  have hside (s : ℝ) (hs : s ∈ Icc R (4*R)) :
      (∫ z in a..b, G (z*s) ((1-z)*s)) ≤ R⁻¹ * ∫ u in (0:ℝ)..4*R, G u (s-u) := by
    have hs' := hR.trans_le hs.1
    have he : (∫ z in a..b, G (z*s) ((1-z)*s)) = s⁻¹ * ∫ u in a*s..b*s, G u (s-u) := by
      have hh := intervalIntegral.integral_comp_mul_right (a := a) (b := b) (fun u => G u (s-u)) hs'.ne'
      simpa only [sub_mul,one_mul,smul_eq_mul] using hh
    rw [he]
    have hpos : 0 ≤ ∫ u in a*s..b*s, G u (s-u) := intervalIntegral.integral_nonneg_of_forall
      (mul_le_mul_of_nonneg_right hab hs'.le) (fun u => hG₀ _ _)
    apply mul_le_mul (inv_anti₀ hR hs.1) _ hpos (inv_nonneg.mpr hR.le)
    apply intervalIntegral.integral_mono_interval (mul_nonneg ha hs'.le)
      (mul_le_mul_of_nonneg_right hab hs'.le) ((mul_le_of_le_one_left hs'.le hb).trans hs.2)
      (Eventually.of_forall fun u => hG₀ _ _)
    exact (hc₂.comp (continuous_const.prodMk continuous_id) : Continuous (fun u => G u (s-u)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral_intervalIntegral_swap (rect_integrable hc₁ a b R (4*R))]
  refine (intervalIntegral.integral_mono_on hR₂ ((continuous_inner hc₁' a b).intervalIntegrable _ _)
    ((continuous_inner hc₂ 0 (4*R)).intervalIntegrable _ _ |>.const_mul _) hside).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap (rect_integrable hc₂ R (4*R) 0 (4*R))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  apply intervalIntegral.integral_mono_on h₀₂ ((continuous_inner hc₂' R (4*R)).intervalIntegrable _ _)
    ((continuous_inner hG (-4*R) (4*R)).intervalIntegrable _ _)
  intro u hu
  rw [intervalIntegral.integral_comp_sub_right (f:=G u)]
  exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by linarith)
    (by linarith [hu.1]) (Eventually.of_forall (hG₀ u))
    ((hG.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable _ _)

def endpointJetConstant : ℝ := 3*256*(2+4*(2*Real.pi)^2)*(1+2*(2*Real.pi)^2)

theorem endpointJetConstant_pos : 0 < endpointJetConstant := by unfold endpointJetConstant; positivity

/-- The signed Fourier rays are evaluated at the actual endpoint coordinate U.
The rectangle method preserves pair correlations. -/
theorem endpoint_jet_cone {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n)
    {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hR : 0 < R) (hpR : (4:ℝ)^j ≤ R) :
    (∫ U in a..b, ∫ s in R..4*R, jetEnergy p n (-(U/3)*s) (-(1-U/3)*s)) ≤
      endpointJetConstant*R*collision p j := by
  let G (u v : ℝ) := jetEnergy p n (-u) (-v)
  have hG : Continuous G.uncurry := by
    change Continuous ((jetEnergy p n).uncurry ∘ (fun w : ℝ × ℝ => (-w.1,-w.2)))
    exact (jetEnergy_continuous p n).comp (continuous_fst.neg.prodMk continuous_snd.neg)
  have hM (u v : ℝ) : 0 ≤ G u v := jetEnergy_nonneg p n _ _
  have hChange :
      (∫ U in a..b, ∫ s in R..4*R, jetEnergy p n (-(U/3)*s) (-(1-U/3)*s)) =
        3*∫ z in a/3..b/3, ∫ s in R..4*R, G (z*s) ((1-z)*s) := by
    let F (z : ℝ) := ∫ s in R..4*R, G (z*s) ((1-z)*s)
    have hh := intervalIntegral.integral_comp_div (a:=a) (b:=b) (f:=F) (c:=3) (by norm_num)
    have he : (fun U : ℝ => ∫ s in R..4*R, jetEnergy p n (-(U/3)*s) (-(1-U/3)*s)) =
        fun U => F (U/3) := by
      funext U
      dsimp only [F,G]
      simp only [neg_mul]
    rw [he,hh]
    rfl
  rw [hChange]
  have hcone := endpoint_cone_integral_le hG hM (show 0 ≤ a/3 by linarith)
    (show a/3 ≤ b/3 by linarith) (show b/3 ≤ 1 by linarith) hR
  refine (mul_le_mul_of_nonneg_left hcone (by norm_num)).trans ?_
  have hFlip : (∫ u in (0:ℝ)..4*R, ∫ v in -4*R..4*R, G u v) =
      ∫ u in -(4*R)..(0:ℝ), ∫ v in -4*R..4*R, jetEnergy p n u v := by
    have hF (u : ℝ) : (∫ v in -4*R..4*R, G u v) =
        ∫ v in -4*R..4*R, jetEnergy p n (-u) v := by
      dsimp only [G]
      simpa only [neg_mul,neg_neg] using
        (intervalIntegral.integral_comp_neg (a:=-4*R) (b:=4*R) (jetEnergy p n (-u)))
    simp_rw [hF]
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=4*R)
        (fun u => ∫ v in -4*R..4*R, jetEnergy p n u v))
  rw [hFlip]
  have hRect : (∫ u in -(4*R)..(0:ℝ), ∫ v in -4*R..4*R, jetEnergy p n u v) ≤
      ∫ u in -4*R..(-4*R+8*R), ∫ v in -4*R..(-4*R+8*R), jetEnergy p n u v := by
    rw [show -4*R+8*R = 4*R by ring, show -(4*R) = -4*R by ring]
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    · exact Eventually.of_forall fun u => intervalIntegral.integral_nonneg_of_forall
        (by linarith) (jetEnergy_nonneg p n u)
    · exact (continuous_inner (jetEnergy_continuous p n) (-4*R) (4*R)).intervalIntegrable _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRect.trans
    (jetEnergy_rectangle hp hjn (hpR.trans (by linarith : R ≤ 8*R)) (-4*R) (-4*R)))
    (inv_nonneg.mpr hR.le)) (by norm_num)).trans_eq ?_
  unfold endpointJetConstant
  field_simp [hR.ne']
  ring

end Favard.CorrelatedPlanar
