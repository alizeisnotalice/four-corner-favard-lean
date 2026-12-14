import Favard.RelativeFourierDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrated local-angle bounds for the actual successive Fourier symbols. -/
noncomputable section
open MeasureTheory Set
namespace Favard


private theorem rect_integrable {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (a b c d : ℝ) : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d) := by
  refine (hF.continuousOn.integrableOn_compact ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set ?_
  exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

private theorem int_inside {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  have h := rect_integrable hF a b c d
  rw [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [intervalIntegral.integral_of_le hcd, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact h.integral_prod_left


private theorem continuous_section {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (z : ℝ) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)

private theorem rectangle_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (hG : Continuous G.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ z ∈ Icc a b, ∀ s ∈ Icc c d, F z s ≤ G z s) :
    (∫ z in a..b, ∫ s in c..d, F z s) ≤ ∫ z in a..b, ∫ s in c..d, G z s := by
  apply intervalIntegral.integral_mono_on hab (int_inside hF hab hcd) (int_inside hG hab hcd)
  intro z hz
  exact intervalIntegral.integral_mono_on hcd ((continuous_section hF z).intervalIntegrable _ _)
    ((continuous_section hG z).intervalIntegrable _ _) (h z hz)

private theorem rectangle_add {F G : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (hG : Continuous G.uncurry) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z in a..b, ∫ s in c..d, F z s+G z s) =
      (∫ z in a..b, ∫ s in c..d, F z s)+(∫ z in a..b, ∫ s in c..d, G z s) := by
  simp_rw [intervalIntegral.integral_add ((continuous_section hF _).intervalIntegrable _ _)
    ((continuous_section hG _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_add (int_inside hF hab hcd) (int_inside hG hab hcd)

private def digitProd (e e' : Bool) (k : ℕ) (z s : ℝ) : ℝ :=
  relativeDigitFactor e k ((1-z)*s)*relativeDigitFactor e' k (z*s)

private theorem digitProd_cont (e e' : Bool) (k : ℕ) : Continuous (digitProd e e' k).uncurry :=
  ((relativeDigitFactor_continuous e k).comp ((continuous_const.sub continuous_fst).mul continuous_snd)).mul
    ((relativeDigitFactor_continuous e' k).comp (continuous_fst.mul continuous_snd))

theorem relativeProductMajorant_continuous (k : ℕ) : Continuous (relativeProductMajorant k).uncurry :=
  ((digitProd_cont false false k).add (digitProd_cont true false k)).add (digitProd_cont false true k)

private theorem majorant_two_band {q l : ℕ} (hql : q ≤ l) {a b R : ℝ} (hR : (4:ℝ)^q ≤ R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in R..2*R, relativeProductMajorant l z s) ≤
      24*relativeDigitConstant^2*R*(3/8:ℝ)^(2*q) := by
  have hr : R ≤ 2*R := by linarith [show (0:ℝ)<4^q by positivity]
  let F := digitProd false false l
  let G := digitProd true false l
  let H := digitProd false true l
  change (∫ z in a..b, ∫ s in R..2*R, (F z s+G z s)+H z s) ≤ _
  have hF : Continuous F.uncurry := digitProd_cont _ _ _
  have hG : Continuous G.uncurry := digitProd_cont _ _ _
  have hH : Continuous H.uncurry := digitProd_cont _ _ _
  rw [rectangle_add (F := fun z s => F z s+G z s) (G := H) (hF.add hG) hH hab hr,
    rectangle_add hF hG hab hr]
  dsimp only [F,G,H,digitProd]
  linarith only [relative_digit_product_band false false hql hR ha hab hb,
    relative_digit_product_band true false hql hR ha hab hb,relative_digit_product_band false true hql hR ha hab hb]

private theorem majorant_four_band (q l : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), relativeProductMajorant l z s) ≤
      72*relativeDigitConstant^2*4^q*(3/8:ℝ)^(2*min q l) := by
  let R := (4:ℝ)^q
  have hr : 0 < R := by dsimp [R]; positivity
  have hq : (4:ℝ)^min q l ≤ R := pow_le_pow_right₀ (by norm_num) (min_le_left q l)
  have h₁ := majorant_two_band (min_le_right q l) hq ha hab hb
  have h₂ := majorant_two_band (min_le_right q l) (hq.trans (show R ≤ 2*R by linarith)) ha hab hb
  have hc := relativeProductMajorant_continuous l
  have hsplit (z : ℝ) : (∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), relativeProductMajorant l z s) =
      (∫ s in R..2*R, relativeProductMajorant l z s) +
      (∫ s in 2*R..2*(2*R), relativeProductMajorant l z s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals ((continuous_section hc z).intervalIntegrable _ _)
      ((continuous_section hc z).intervalIntegrable _ _)]
    rw [pow_succ,show 2*(2*R) = (4:ℝ)^q*4 by dsimp [R]; ring]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (int_inside hc hab (by linarith : R ≤ 2*R))
    (int_inside hc hab (by linarith : 2*R ≤ 2*(2*R)))]
  change _ ≤ 72*relativeDigitConstant^2*R*_
  linarith only [h₁,h₂]

private theorem scale4_ratio {a b : ℕ} (hab : a ≤ b) :
    ((4:ℝ)^a / (4:ℝ)^b)^4 = (1/256:ℝ)^(b-a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, pow_add, div_mul_eq_div_div, div_self (by positivity), div_pow,
    one_pow, ← pow_mul, Nat.mul_comm k 4, pow_mul, div_pow, one_pow]
  norm_num

private theorem multiplier_on_band (l q : ℕ) {s : ℝ} (hs : s ∈ Set.Icc ((4:ℝ)^q) ((4:ℝ)^(q+1))) :
    min ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4) ≤ 256 * symbolBandWeight l q := by
  have hR : (0:ℝ) < 4^q := by positivity
  have hspos := hR.trans_le hs.1
  rw [abs_of_pos hspos]
  by_cases h : q ≤ l
  · simp only [symbolBandWeight, h, ↓reduceIte]
    refine (min_le_left _ _).trans ?_
    have hp : s/(4:ℝ)^l ≤ 4*((4:ℝ)^q/4^l) := by
      have hb := div_le_div_of_nonneg_right hs.2 (show 0 ≤ (4:ℝ)^l by positivity)
      simpa only [pow_succ', mul_div_assoc] using hb
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ s/(4:ℝ)^l) hp 4
    rw [mul_pow, scale4_ratio h] at h4
    norm_num at h4
    exact h4
  · simp only [symbolBandWeight, h, ↓reduceIte]
    refine (min_le_right _ _).trans ?_
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ (4:ℝ)^l/s)
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (4:ℝ)^l) hR hs.1) 4
    rw [scale4_ratio (Nat.le_of_not_ge h)] at h4
    exact h4.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

def relativeBandConstant : ℝ := 3*(100*Real.pi^2)^2*16*256*72*relativeDigitConstant^2

theorem relativeBandConstant_pos : 0 < relativeBandConstant := by
  unfold relativeBandConstant
  have := relativeDigitConstant_pos
  positivity

theorem relativeSymbolEnergy_four_band (e : Bool) (l q : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), relativeSymbolEnergy e l z s) ≤
      relativeBandConstant*(if e then (64:ℝ) else 4)^q*(3/8:ℝ)^(2*min q l)*symbolBandWeight l q := by
  let R := (4:ℝ)^q
  let B : ℝ := if e then 16^q else 1
  let C := 3*(100*Real.pi^2)^2
  let K := C*(16*B)*(256*symbolBandWeight l q)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; split <;> positivity
  have hW := (symbolBandWeight_pos l q).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hemp : R ≤ (4:ℝ)^(q+1) := by rw [pow_succ]; change R ≤ R*4; linarith
  have heR : R^2 = (16:ℝ)^q := by
    dsimp [R]
    rw [← pow_mul,Nat.mul_comm q 2,pow_mul]
    norm_num
  have hpt (z : ℝ) (hz : z ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc R ((4:ℝ)^(q+1))) :
      relativeSymbolEnergy e l z s ≤ K*relativeProductMajorant l z s := by
    have hsz : (if e then (max 1 |s|)^2 else 1) ≤ 16*B := by
      have hs₁ := hR.trans hs.1
      rw [abs_of_nonneg (by linarith : 0 ≤ s),max_eq_right hs₁]
      cases e
      · norm_num [B]
      · change s^2 ≤ 16*16^q
        have hh := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs.2 2
        rw [pow_succ (4:ℝ) q,mul_pow] at hh
        change s^2 ≤ R^2*4^2 at hh
        rw [heR] at hh
        linarith only [hh]
    refine (relativeSymbolEnergy_pointwise e l ⟨ha.trans hz.1,hz.2.trans hb⟩ s).trans ?_
    apply mul_le_mul_of_nonneg_right _ (relativeProductMajorant_nonneg _ _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsz hC) (multiplier_on_band l q hs)
      (le_min (by positivity) (by positivity)) (by positivity)
  have h := rectangle_mono (relativeSymbolEnergy_continuous e l)
    (G := fun z s => K*relativeProductMajorant l z s)
    (continuous_const.mul (relativeProductMajorant_continuous l)) hab hemp hpt
  simp_rw [intervalIntegral.integral_const_mul] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (majorant_four_band q l ha hab hb) hK)).trans_eq ?_
  dsimp only [K,C,B,relativeBandConstant]
  cases e
  · simp only [Bool.false_eq_true,↓reduceIte]
    ring
  · simp only [↓reduceIte]
    rw [show (64:ℝ)^q = (16:ℝ)^q*4^q by rw [← mul_pow]; norm_num]
    ring

private theorem digitFactor_uniform (e : Bool) (l : ℕ) (x : ℝ) :
    relativeDigitFactor e l x ≤ relativeDigitConstant := by
  have hc : Fintype.card (DiffWord 0) = 1 := by change Fintype.card Unit = 1; simp
  have hz : digitFourier 0 = fun _ => 1 := by
    funext t
    simp [digitFourier,fourierAtom,phaseRate,diffPrefixWeight,diffPrefixCenter,diffPrefixCode,hc]
  cases e
  · have h := digitFourier_truncate (Nat.zero_le l) x
    simp [hz] at h
    change ‖digitFourier l x‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    unfold relativeDigitConstant
    nlinarith only [sq_nonneg (2*Real.pi)]
  · have h := digitFourier_derivative_truncate (Nat.zero_le l) x
    simp [hz] at h
    change ‖deriv (digitFourier l) x‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    unfold relativeDigitConstant
    nlinarith only [sq_nonneg (2*Real.pi)]

private theorem majorant_uniform (l : ℕ) (z s : ℝ) :
    relativeProductMajorant l z s ≤ 3*relativeDigitConstant^2 := by
  have h (e e' : Bool) : relativeDigitFactor e l ((1-z)*s)*relativeDigitFactor e' l (z*s) ≤
      relativeDigitConstant^2 := by
    rw [sq]
    exact mul_le_mul (digitFactor_uniform _ _ _) (digitFactor_uniform _ _ _)
      (relativeDigitFactor_nonneg _ _ _) relativeDigitConstant_pos.le
  unfold relativeProductMajorant
  linarith only [h false false,h true false,h false true]

private theorem small_point (e : Bool) (l : ℕ) {z s : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 1) :
    relativeSymbolEnergy e l z s ≤ relativeBandConstant*(1/256:ℝ)^l := by
  have h := relativeSymbolEnergy_pointwise e l hz s
  simp only [max_eq_left hs,one_pow,ite_self,mul_one] at h
  have hcut : min ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4) ≤ (1/256:ℝ)^l := by
    refine (min_le_left _ _).trans ?_
    have hr := pow_le_pow_left₀ (div_nonneg (abs_nonneg s) (by positivity : 0 ≤ (4:ℝ)^l))
      (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (4:ℝ)^l)) 4
    simpa only [pow_zero,Nat.sub_zero] using hr.trans_eq (by
      simpa only [pow_zero,Nat.sub_zero] using scale4_ratio (Nat.zero_le l))
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hcut (show 0 ≤ 3*(100*Real.pi^2)^2 by positivity))
    (majorant_uniform l z s) (relativeProductMajorant_nonneg _ _ _) (by positivity)
  refine (h.trans hh).trans ?_
  unfold relativeBandConstant
  have hp : (0:ℝ) ≤ (3*(100*Real.pi^2)^2)*relativeDigitConstant^2*(1/256:ℝ)^l := by positivity
  linarith only [hp]

theorem relativeSymbolEnergy_low_band (e : Bool) (l : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ z in a..b, ∫ s in (0:ℝ)..1, relativeSymbolEnergy e l z s) ≤
      relativeBandConstant*(1/256:ℝ)^l := by
  let K := relativeBandConstant*(1/256:ℝ)^l
  have h := rectangle_mono (relativeSymbolEnergy_continuous e l) (G := fun _ _ => K)
    continuous_const hab (by norm_num : (0:ℝ) ≤ 1) (fun z hz s hs =>
    small_point e l ⟨ha.trans hz.1,hz.2.trans hb⟩ (by simpa only [abs_of_nonneg hs.1] using hs.2))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at h
  exact h.trans (mul_le_of_le_one_left (mul_nonneg relativeBandConstant_pos.le (by positivity)) (by linarith))

theorem relativeSymbolEnergy_nonneg (e : Bool) (l : ℕ) (z s : ℝ) :
    0 ≤ relativeSymbolEnergy e l z s := by cases e <;> exact sq_nonneg _

theorem relativeSymbolEnergy_dominated (e : Bool) (l : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    relativeSymbolEnergy e l z s ≤ 2*relativeBandConstant*((4:ℝ)^l)^4*(1+s^2)⁻¹ := by
  let T := (4:ℝ)^l
  have hT : (1:ℝ) ≤ T := one_le_pow₀ (by norm_num)
  have hT4 : 1 ≤ T^4 := one_le_pow₀ hT
  have hR := relativeBandConstant_pos.le
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change _ ≤ 2*relativeBandConstant*T^4
  by_cases hs : |s| ≤ 1
  · have hp := (small_point e l hz hs).trans (mul_le_of_le_one_right hR (pow_le_one₀ (by norm_num) (by norm_num)))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hsq
    have h := mul_le_mul hp (show 1+s^2 ≤ 2 by linarith) (by positivity) hR
    linarith only [h,le_mul_of_one_le_right (by positivity : 0 ≤ 2*relativeBandConstant) hT4]
  · have hs' : 1 ≤ |s| := le_of_not_ge hs
    have hspos : 0 < |s| := lt_of_lt_of_le zero_lt_one hs'
    have hsq := one_le_pow₀ hs' (n := 2)
    have hh := relativeSymbolEnergy_pointwise e l hz s
    have hv : (if e then (max 1 |s|)^2 else 1) ≤ |s|^2 := by
      rw [max_eq_right hs']; cases e
      · exact hsq
      · exact le_rfl
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*(100*Real.pi^2)^2 by positivity))
      (min_le_right ((|s|/T)^4) ((T/|s|)^4)) (le_min (by positivity) (by positivity)) (by positivity)
    have h₂ := mul_le_mul h₁ (majorant_uniform l z s) (relativeProductMajorant_nonneg _ _ _) (by positivity)
    have h₃ := mul_le_mul (hh.trans h₂) (show 1+s^2 ≤ 2*|s|^2 by rw [sq_abs] at hsq ⊢; linarith)
      (by positivity) (by positivity)
    refine h₃.trans ?_
    have he : 3*(100*Real.pi^2)^2*|s|^2*(T/|s|)^4*(3*relativeDigitConstant^2)*(2*|s|^2) =
        2*(3*(100*Real.pi^2)^2*(3*relativeDigitConstant^2))*T^4 := by field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold relativeBandConstant
    have hp : 0 ≤ (100*Real.pi^2)^2*relativeDigitConstant^2 := by positivity
    linarith only [hp]

theorem relativeSymbolEnergy_integrable_prod (e : Bool) (l : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    Integrable (relativeSymbolEnergy e l).uncurry ((volume.restrict (Ioc a b)).prod volume) := by
  let K := 2*relativeBandConstant*((4:ℝ)^l)^4
  have h := (integrable_const (μ := volume.restrict (Ioc a b)) K).mul_prod integrable_inv_one_add_sq
  apply h.mono' (relativeSymbolEnergy_continuous e l).aestronglyMeasurable
  have he : ∀ᵐ (p : ℝ × ℝ) ∂(volume.restrict (Ioc a b)).prod (volume : Measure ℝ), p.1 ∈ Ioc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact Filter.Eventually.of_forall (fun _ => hz)
  filter_upwards [he] with p hp
  change ‖relativeSymbolEnergy e l p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (relativeSymbolEnergy_nonneg _ _ _ _)]
  exact relativeSymbolEnergy_dominated e l ⟨ha.trans hp.1.le,hp.2.trans hb⟩ p.2

end Favard
