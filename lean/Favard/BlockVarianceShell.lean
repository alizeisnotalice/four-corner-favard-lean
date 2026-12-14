import Favard.BlockVarianceUncut
import Mathlib.MeasureTheory.Integral.Prod

/-! A common angular majorant for slope-dependent positive parameters. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

private theorem blockChangeMoment_nonneg (j k : ℕ) (t : ℝ) : 0 ≤ blockChangeMoment j k t :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem blockChangeMoment_le_energy (j k : ℕ) (t : ℝ) :
    blockChangeMoment j k t ≤ energy k t+energy j t := by
  unfold blockChangeMoment energy
  rw [← integral_add (integrable_Z_sq k t) (integrable_Z_sq j t)]
  refine integral_mono (integrable_blockChangeSq j k t) ((integrable_Z_sq k t).add (integrable_Z_sq j t)) fun x => ?_
  change (Z k t x-Z j t x)^2 ≤ Z k t x^2+Z j t x^2
  nlinarith only [mul_nonneg (Z_nonneg k t x) (Z_nonneg j t x)]

private theorem blockChangeMoment_measurable (j k : ℕ) : Measurable (blockChangeMoment j k) :=
  (((blockVariance_measurable_Z k).sub (blockVariance_measurable_Z j)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- Slope integrability of the actual squared block change. -/
theorem blockChangeMoment_integrable (j k : ℕ) : IntegrableOn (blockChangeMoment j k) (Ioc (1/2:ℝ) 1) :=
  ((energy_intervalIntegrable k).1.add (energy_intervalIntegrable j).1).mono'
    (blockChangeMoment_measurable j k).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (blockChangeMoment_nonneg j k t)]
      exact blockChangeMoment_le_energy j k t)

/-- `P` bounds `2*L*tilt t`. The coefficient of the final, signed defect is one. -/
def blockVarianceUniformBudget (u L d : ℕ) (t qmin Q q₀ P θ η ρ : ℝ) : ℝ :=
  2*blockLocalError u L d t + 4*L*|limitingRate t-tilt t| +
  (2*P+2*qmin⁻¹+2*q₀⁻¹+4*P*η⁻¹)*((4:ℝ)^d)⁻¹ +
  (P*(η+Q*ρ/2+q₀/2))*energy u t + (P*q₀/2)*energy (u-2*d) t +
  (2*θ+P*Q*ρ⁻¹/2)*blockChangeMoment (u-2*d) u t +
  (2*θ⁻¹)*blockChangeMoment u (u+L) t + (blockChangeMoment u (u+L) t - 2*L*tilt t)

private theorem blockVariance_budget_scalar {l p P δ A D q qmin Q q₀ θ η ρ E E₀ T U : ℝ}
    (hP₀ : 0≤2*l*p) (hP : 2*l*p ≤ P) (hδ : 0≤δ) (hmin : 0<qmin) (h₀ : 0<q₀)
    (hminq : qmin≤q) (hqQ : q≤Q) (hη : 0<η) (hρ : 0<ρ)
    (hE : 0≤E) (hE₀ : 0≤E₀) (hT : 0≤T) :
    (A+2*l*|D-p|+(2*l*p+2*q⁻¹)*δ+(θ*T+θ⁻¹*U)) +
    (A+2*l*|D-p|+(2*l*p+2*q₀⁻¹)*δ+(θ*T+θ⁻¹*U)) +
    (2*l*p)*(((η*E+η⁻¹*(4*δ))/2+q*(ρ*E+ρ⁻¹*T)/2)+
      ((η*E+η⁻¹*(4*δ))/2+q₀*(E+E₀)/2))+(U-2*l*p) ≤
    2*A+4*l*|D-p|+(2*P+2*qmin⁻¹+2*q₀⁻¹+4*P*η⁻¹)*δ+
    (P*(η+Q*ρ/2+q₀/2))*E+(P*q₀/2)*E₀+(2*θ+P*Q*ρ⁻¹/2)*T+(2*θ⁻¹)*U+(U-2*l*p) := by
  have hq₀ : 0 ≤ q := hmin.le.trans hminq
  have hQ : 0 ≤ Q := hq₀.trans hqQ
  have hP' : 0 ≤ P := hP₀.trans hP
  have hi := inv_anti₀ hmin hminq
  have hA : (2*l*p+2*q⁻¹)*δ ≤ (P+2*qmin⁻¹)*δ :=
    mul_le_mul_of_nonneg_right (add_le_add hP (mul_le_mul_of_nonneg_left hi (by norm_num))) hδ
  have hB : (2*l*p+2*q₀⁻¹)*δ ≤ (P+2*q₀⁻¹)*δ :=
    mul_le_mul_of_nonneg_right (add_le_add hP le_rfl) hδ
  let w := (η*E+η⁻¹*(4*δ))/2
  let b := ρ*E+ρ⁻¹*T
  let c := q₀*(E+E₀)/2
  have hw : 0≤w := by dsimp [w]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have hqb : q*b/2 ≤ Q*b/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqQ hb) (by norm_num)
  have hC : (2*l*p)*((w+q*b/2)+(w+c)) ≤ P*((w+Q*b/2)+(w+c)) :=
    mul_le_mul hP (add_le_add (add_le_add le_rfl hqb) le_rfl) (by positivity) hP'
  dsimp [w,b,c] at hC
  linear_combination hA + hB + hC

/-- Uniform pointwise majorization used before averaging on a shell. -/
theorem blockVariance_uncut_uniform (u L d : ℕ) (hd : 2*d ≤ u) {t q qmin Q q₀ P θ η ρ : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) (hmin : 0<qmin) (hminq : qmin≤q) (hqQ : q≤Q)
    (hq₀ : 0<q₀) (hP : 2*L*tilt t ≤ P) (hθ : 0<θ) (hη : 0<η) (hρ : 0<ρ) :
    |(∫ x, Real.exp (-q*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) -
      2*L*tilt t*(∫ x,Z u t x * Real.exp (-q*Z u t x))| ≤
      blockVarianceUniformBudget u L d t qmin Q q₀ P θ η ρ := by
  refine (blockVariance_uncut u L d hd hl hu (hmin.trans_le hminq) hq₀ hθ hη hρ).trans ?_
  have hp : 0≤tilt t := div_nonneg (sub_nonneg.mpr hl) (by linarith : 0≤1+t)
  have hP₀ : 0≤2*(L:ℝ)*tilt t := by positivity
  exact @blockVariance_budget_scalar (L:ℝ) (tilt t) P (((4:ℝ)^d)⁻¹) (blockLocalError u L d t)
    (limitingRate t) q qmin Q q₀ θ η ρ (energy u t) (energy (u-2*d) t)
    (blockChangeMoment (u-2*d) u t) (blockChangeMoment u (u+L) t)
    hP₀ hP (by positivity) hmin hq₀ hminq hqQ hη hρ
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (blockChangeMoment_nonneg _ _ _)

private theorem blockLocalError_integrable (u L d : ℕ) :
    IntegrableOn (blockLocalError u L d) (Ioc (1/2:ℝ) 1) :=
  integrable_finsetSum _ (fun i _ => localErrorBudget_integrable (u+i) d)

private theorem blockVariance_tilt_integrable : IntegrableOn tilt (Ioc (1/2:ℝ) 1) := by
  have h : ContinuousOn tilt (Icc (1/2:ℝ) 1) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id)
      (fun t ht => show 1+t ≠ 0 by linarith [ht.1])
  exact (h.intervalIntegrable_of_Icc (by norm_num)).1

private theorem blockVariance_rateDefect_integrable :
    IntegrableOn (fun t => |limitingRate t-tilt t|) (Ioc (1/2:ℝ) 1) :=
  (angular_density_convergence.1.sub blockVariance_tilt_integrable).abs

/-- The angular majorant is integrable independently of the slope dependence of `q`. -/
theorem blockVarianceUniformBudget_integrable (u L d : ℕ) (qmin Q q₀ P θ η ρ : ℝ) :
    IntegrableOn (fun t => blockVarianceUniformBudget u L d t qmin Q q₀ P θ η ρ) (Ioc (1/2:ℝ) 1) := by
  have hA := (blockLocalError_integrable u L d).const_mul 2
  have hD := blockVariance_rateDefect_integrable.const_mul (4*(L:ℝ))
  have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc (1/2:ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hE := (energy_intervalIntegrable u).1.const_mul (P*(η+Q*ρ/2+q₀/2))
  have hE₀ := (energy_intervalIntegrable (u-2*d)).1.const_mul (P*q₀/2)
  have hT := (blockChangeMoment_integrable (u-2*d) u).const_mul (2*θ+P*Q*ρ⁻¹/2)
  have hU := blockChangeMoment_integrable u (u+L)
  have hP := blockVariance_tilt_integrable.const_mul (2*(L:ℝ))
  exact (((((((hA.add hD).add (hconst _)).add hE).add hE₀).add hT).add (hU.const_mul _)).add (hU.sub hP))

/-- Integration on a slope interval preserves the sign of the unweighted
second-moment defect in the averaged majorant. -/
theorem blockVarianceUniformBudget_integral (u L d : ℕ) (qmin Q q₀ P θ η ρ : ℝ)
    {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, blockVarianceUniformBudget u L d t qmin Q q₀ P θ η ρ) =
    2*(∫ t in a..b, blockLocalError u L d t) + 4*L*(∫ t in a..b, |limitingRate t-tilt t|) +
    (b-a)*((2*P+2*qmin⁻¹+2*q₀⁻¹+4*P*η⁻¹)*((4:ℝ)^d)⁻¹) +
    (P*(η+Q*ρ/2+q₀/2))*(∫ t in a..b,energy u t) + (P*q₀/2)*(∫ t in a..b, energy (u-2*d) t) +
    (2*θ+P*Q*ρ⁻¹/2)*(∫ t in a..b, blockChangeMoment (u-2*d) u t) +
    (2*θ⁻¹)*(∫ t in a..b, blockChangeMoment u (u+L) t) +
    ((∫ t in a..b, blockChangeMoment u (u+L) t)-2*L*(∫ t in a..b,tilt t)) := by
  have subI : Ioc a b ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc ha hb
  have hi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (1/2:ℝ) 1)) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hf.mono_set subI)
  have hA := (hi (blockLocalError_integrable u L d)).const_mul 2
  have hD := (hi blockVariance_rateDefect_integrable).const_mul (4*(L:ℝ))
  have hC (c : ℝ) : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hE := (hi (energy_intervalIntegrable u).1).const_mul (P*(η+Q*ρ/2+q₀/2))
  have hE₀ := (hi (energy_intervalIntegrable (u-2*d)).1).const_mul (P*q₀/2)
  have hT := (hi (blockChangeMoment_integrable (u-2*d) u)).const_mul (2*θ+P*Q*ρ⁻¹/2)
  have hU := hi (blockChangeMoment_integrable u (u+L))
  have hP := (hi blockVariance_tilt_integrable).const_mul (2*(L:ℝ))
  unfold blockVarianceUniformBudget
  rw [intervalIntegral.integral_add ((((((hA.add hD).add (hC _)).add hE).add hE₀).add hT).add (hU.const_mul _)) (hU.sub hP),
    intervalIntegral.integral_add (((((hA.add hD).add (hC _)).add hE).add hE₀).add hT) (hU.const_mul _),
    intervalIntegral.integral_add ((((hA.add hD).add (hC _)).add hE).add hE₀) hT,
    intervalIntegral.integral_add (((hA.add hD).add (hC _)).add hE) hE₀,
    intervalIntegral.integral_add ((hA.add hD).add (hC _)) hE,
    intervalIntegral.integral_add (hA.add hD) (hC _), intervalIntegral.integral_add hA hD,
    intervalIntegral.integral_sub hU hP]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- The actual dyadic shell majorant when the lower parameter is `n⁻⁴`.
The angular integral is expanded by `blockVarianceUniformBudget_integral`. -/
theorem blockVariance_shell (n u L d : ℕ) (hn : 0<n) (hd : 2*d ≤ u) {a Q θ η ρ : ℝ}
    (ha : 0<a) (ha₁ : a≤1/4) (hθ : 0<θ) (hη : 0<η) (hρ : 0<ρ)
    {q : ℝ → ℝ} (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), ((n:ℝ)^4)⁻¹ ≤ q t ∧ q t ≤ Q) :
    let qmin := ((n:ℝ)^4)⁻¹
    let G (t : ℝ) := blockVarianceUniformBudget u L d t qmin Q qmin (4*L*a) θ η ρ
    IntervalIntegrable G volume (1/2+a) (1/2+2*a) ∧
      ∀ t ∈ Icc (1/2+a) (1/2+2*a),
      |(∫ x, Real.exp (-q t*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) -
        2*L*tilt t*(∫ x,Z u t x*Real.exp (-q t*Z u t x))| ≤ G t := by
  intro qmin G
  have hqmin : 0 < qmin := by dsimp [qmin]; positivity
  have hs : Ioc (1/2+a) (1/2+2*a) ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc (by linarith) (by linarith)
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((blockVarianceUniformBudget_integrable u L d qmin Q qmin (4*L*a) θ η ρ).mono_set hs), ?_⟩
  intro t ht
  have ht₀ : 1/2 ≤ t := by linarith [ht.1]
  have ht₁ : t ≤ 1 := by linarith [ht.2]
  have hp : tilt t ≤ 2*a := by
    apply (div_le_iff₀ (by linarith : 0<1+t)).2
    nlinarith only [ht.2,mul_nonneg ha.le (show 0≤t by linarith)]
  have hP : 2*L*tilt t ≤ 4*L*a := by
    convert mul_le_mul_of_nonneg_left hp (show 0≤2*(L:ℝ) by positivity) using 1
    ring
  exact blockVariance_uncut_uniform u L d hd ht₀ ht₁ hqmin (hq t ht).1 (hq t ht).2 hqmin hP hθ hη hρ


/-- A measurable slope parameter gives an integrable absolute defect on the shell. -/
theorem blockVariance_shell_integrable (n u L d : ℕ) (hn : 0<n) (hd : 2*d ≤ u) {a Q θ η ρ : ℝ}
    (ha : 0<a) (ha₁ : a≤1/4) (hθ : 0<θ) (hη : 0<η) (hρ : 0<ρ) {q : ℝ → ℝ}
    (hqm : Measurable q) (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), ((n:ℝ)^4)⁻¹ ≤ q t ∧ q t ≤ Q) :
    IntervalIntegrable (fun t =>
      |(∫ x, Real.exp (-q t*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) -
        2*L*tilt t*(∫ x,Z u t x*Real.exp (-q t*Z u t x))|) volume (1/2+a) (1/2+2*a) := by
  obtain ⟨hG,h⟩ := blockVariance_shell n u L d hn hd ha ha₁ hθ hη hρ hq
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  have hExp (j : ℕ) : Measurable (fun tx : ℝ × ℝ => Real.exp (-q tx.1*Z j tx.1 tx.2)) :=
    (((hqm.comp measurable_fst).neg).mul (blockVariance_measurable_Z j)).exp
  have hSq : Measurable (fun t =>
      ∫ x, Real.exp (-q t*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) :=
    ((hExp (u-2*d)).mul (((blockVariance_measurable_Z (u+L)).sub
      (blockVariance_measurable_Z u)).pow_const 2)).stronglyMeasurable.integral_prod_right'.measurable
  have hF : Measurable (fun t => ∫ x, Z u t x*Real.exp (-q t*Z u t x)) :=
    ((blockVariance_measurable_Z u).mul (hExp u)).stronglyMeasurable.integral_prod_right'.measurable
  have hp : Measurable tilt := (measurable_id.sub measurable_const).div (measurable_const.add measurable_id)
  have hm : Measurable (fun t => |(∫ x, Real.exp (-q t*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2)
      -2*L*tilt t*(∫ x,Z u t x*Real.exp (-q t*Z u t x))|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.mul_apply] using
      (hSq.sub (((measurable_const (a := 2*(L:ℝ))).mul hp).mul hF)).norm
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  refine hG.1.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (1/2+a) (1/2+2*a)))] with t ht
  rw [Real.norm_eq_abs,abs_abs]
  exact h t (Ioc_subset_Icc_self ht)

/-- The averaged absolute variance defect for a slope-dependent parameter. -/
theorem blockVariance_shell_integral_le (n u L d : ℕ) (hn : 0<n) (hd : 2*d ≤ u) {a Q θ η ρ : ℝ}
    (ha : 0<a) (ha₁ : a≤1/4) (hθ : 0<θ) (hη : 0<η) (hρ : 0<ρ)
    {q : ℝ → ℝ} (hq : ∀ t ∈ Icc (1/2+a) (1/2+2*a), ((n:ℝ)^4)⁻¹ ≤ q t ∧ q t ≤ Q) :
    (∫ t in (1/2+a)..(1/2+2*a),
      |(∫ x, Real.exp (-q t*Z (u-2*d) t x)*blockCountChange u (u+L) t x^2) -
        2*L*tilt t*(∫ x,Z u t x*Real.exp (-q t*Z u t x))|) ≤
    ∫ t in (1/2+a)..(1/2+2*a),
      blockVarianceUniformBudget u L d t (((n:ℝ)^4)⁻¹) Q (((n:ℝ)^4)⁻¹) (4*L*a) θ η ρ := by
  obtain ⟨hG,h⟩ := blockVariance_shell n u L d hn hd ha ha₁ hθ hη hρ hq
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hG.1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (1/2+a) (1/2+2*a)))] with t ht
  exact h t (Ioc_subset_Icc_self ht)

end Favard
