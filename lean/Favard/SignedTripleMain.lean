import Favard.SignedTripleMainChart

/-! The global angular average of the third absolute moment, with explicit
short multiplicity, positive pair and separated chart budgets. -/
noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

private theorem integrable_positive_factorial {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    Integrable (fun x => pulse true n t x*((pulse true n t x)-1)) := by
  have hJ := integrable_pulse true n t
  have hp (x : ℝ) : ‖pulse true n t x-1‖ ≤ (4:ℝ)^n+1 := by
    calc
      _ ≤ ‖pulse true n t x‖ + ‖(1:ℝ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one,Real.norm_eq_abs]
        exact add_le_add ((abs_pulse_le true n t x).trans
          ((pulse_majorant_le_Z hl hu n x).trans (Z_le_pow ..))) le_rfl
  exact hJ.mul_bdd (hJ.aestronglyMeasurable.sub aestronglyMeasurable_const) (ae_of_all _ hp)

private theorem integrable_positive_cubic {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    Integrable (fun x => pulse true n t x*(pulse false n t x)^2) := by
  have hB (e : Bool) (x : ℝ) : ‖pulse e n t x‖ ≤ (4:ℝ)^n := by
    rw [Real.norm_eq_abs]
    exact (abs_pulse_le e n t x).trans ((pulse_majorant_le_Z hl hu n x).trans (Z_le_pow ..))
  have hD := integrable_pulse false n t
  have hs : Integrable (fun x => (pulse false n t x)^2) := by
    simpa only [pow_two] using hD.mul_bdd hD.aestronglyMeasurable (ae_of_all _ (hB false))
  exact hs.bdd_mul (integrable_pulse true n t).aestronglyMeasurable (ae_of_all _ (hB true))

def angularMoment (n : ℕ) (W : ℝ → ℝ) :=
  ∫ z, W z*(∫ x, |signedChange n (bandSlope z) x|^3)

def angularMass (n : ℕ) (W : ℝ → ℝ) (z : ℝ) :=
  W z*(∫ x, pulse true n (bandSlope z) x)

def angularPairs (n : ℕ) (W : ℝ → ℝ) (z : ℝ) :=
  let J := pulse true n (bandSlope z)
  W z*(∫ x, J x*(J x-1))

theorem angularMass_eq (n : ℕ) {W : ℝ → ℝ}
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) (z : ℝ) :
    angularMass n W z = W z*(2*tilt (bandSlope z)) := by
  unfold angularMass
  by_cases hz : z ∈ Icc (1/3:ℝ) (1/2)
  · rw [pulse_mass n (slope_facts hz).1]
  · rw [hSupp z hz,zero_mul,zero_mul]

theorem angularPairs_eq (n : ℕ) (W : ℝ → ℝ) (z : ℝ) :
    angularPairs n W z = W z*(∫ x,
      (changeBirths n (bandSlope z) x+changeDeaths n (bandSlope z) x)*
      ((changeBirths n (bandSlope z) x+changeDeaths n (bandSlope z) x)-1)) := by
  simp only [angularPairs,pulse_majorant_eq]

/-- Full signed third moment after angular averaging. The long-chart hypothesis
is used only for s ≥ l and the three actual positions of the majorant pulse. -/
theorem angularMoment_le (q l : ℕ) {W : ℝ → ℝ} {U M B₁ B₂ E : ℝ}
    (hM : 1 ≤ M) (hE : 0 ≤ E) (hW : Measurable W)
    (hW₀ : ∀ z, 0 ≤ W z) (hWb : ∀ z, |W z| ≤ U)
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0)
    (hshort : ∀ z ∈ Icc (1/3:ℝ) (1/2), W z ≠ 0 → ∀ x, Z l (bandSlope z) x ≤ M)
    (hI₁ : Integrable (angularMass (l+q) W))
    (hI₂ : Integrable (angularPairs (l+q) W))
    (hMass : (∫ z, angularMass (l+q) W z) ≤ B₁)
    (hPair : (∫ z, angularPairs (l+q) W z) ≤ B₂)
    (hLong : 0 < q → ∀ (j s : ℕ), l ≤ s → ∀ e f h,
      (e = false ∨ h = false) → |normalizedSignedChart W e f h j s| ≤ E) :
    angularMoment (l+q) W ≤ B₁+3*M*B₂+12*(q:ℝ)^2*E := by
  let Chart (e f h : Bool) (j s : ℕ) (z : ℝ) :=
    W z*(∫ x, chartAt e f h j s (bandSlope z) x)
  let g (z : ℝ) := 4*∑ m ∈ Finset.range q, ∑ s ∈ Finset.range m,
    (Chart false false true (m-1-s) (l+s) z+Chart true false false (m-1-s) (l+s) z+
      Chart false true false (m-1-s) (l+s) z)
  have hi (e f h : Bool) (j s : ℕ) : Integrable (Chart e f h j s) :=
    (integral_chartAt_eq_normalizedSignedChart hW hSupp hWb e f h j s).1
  have hg : Integrable g :=
    (integrable_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun s _ => ((hi false false true _ _).add (hi true false false _ _)).add
        (hi false true false _ _)))).const_mul 4
  have hpoint (z : ℝ) :
      W z*(∫ x, |signedChange (l+q) (bandSlope z) x|^3) ≤
        angularMass (l+q) W z+3*M*angularPairs (l+q) W z+g z := by
    by_cases hz₀ : W z=0
    · simp [angularMass,angularPairs,g,Chart,hz₀]
    have hz : z ∈ Icc (1/3:ℝ) (1/2) := by
      by_contra hn
      exact hz₀ (hSupp z hn)
    let t := bandSlope z
    let J := pulse true (l+q) t
    let D := pulse false (l+q) t
    have ht := slope_facts hz
    have hfar := integral_far_by_split ht.1 ht.2.1 q l
    have hJ := integrable_pulse true (l+q) t
    have hJP := integrable_positive_factorial ht.1 ht.2.1 (l+q)
    have hJ0 : Integrable (fun x => J x+3*M*(J x*(J x-1))) := hJ.add (hJP.const_mul _)
    have hcmp : (∫ x, J x*(D x)^2) ≤ ∫ x, J x+3*M*(J x*(J x-1))+far q l t x := by
      apply integral_mono (integrable_positive_cubic ht.1 ht.2.1 _) (hJ0.add hfar.1)
      intro x
      change J x*(D x)^2 ≤ J x+3*M*(J x*(J x-1))+far q l t x
      rw [show J x*(D x)^2 = near q l t x+far q l t x from pulse_cube_eq_near_add_far q l t x]
      have hn := near_le ht.1 ht.2.1 hM q l (hshort z hz hz₀) x
      change near q l t x + far q l t x ≤ J x+3*M*(J x*(J x-1))+far q l t x
      change near q l t x ≤ J x+3*M*((J x)^2-J x) at hn
      linarith only [hn,show J x*(J x-1)=(J x)^2-J x by ring]
    have hcomp := mul_le_mul_of_nonneg_left
      ((integral_pulse_cube_majorant (l+q) ht.1 ht.2.1).trans hcmp) (hW₀ z)
    rw [integral_add hJ0 hfar.1, integral_add hJ (hJP.const_mul _), integral_const_mul,hfar.2] at hcomp
    unfold angularMass angularPairs g Chart
    simpa only [mul_add,Finset.mul_sum,mul_left_comm] using hcomp
  have htotal := integral_mono_of_nonneg
    (ae_of_all _ (fun z => mul_nonneg (hW₀ z) (integral_nonneg fun x => by positivity)))
    ((hI₁.add (hI₂.const_mul _)).add hg) (ae_of_all _ hpoint)
  have hchart (e f h : Bool) (j s : ℕ) :
      (∫ z, Chart e f h j s z) = normalizedSignedChart W e f h j s :=
    (integral_chartAt_eq_normalizedSignedChart hW hSupp hWb e f h j s).2
  have hgB : (∫ z, g z) ≤ 12*(q:ℝ)^2*E := by
    unfold g
    have hI (m s : ℕ) : Integrable (fun z => Chart false false true (m-1-s) (l+s) z+
        Chart true false false (m-1-s) (l+s) z+Chart false true false (m-1-s) (l+s) z) :=
      ((hi false false true _ _).add (hi true false false _ _)).add (hi false true false _ _)
    have hJ (m : ℕ) : Integrable (fun z => ∑ s ∈ Finset.range m,
        (Chart false false true (m-1-s) (l+s) z+Chart true false false (m-1-s) (l+s) z+
         Chart false true false (m-1-s) (l+s) z)) :=
      integrable_finsetSum _ (fun s _ => hI m s)
    rw [integral_const_mul,integral_finsetSum _ (fun m _ => hJ m)]
    have hm (m : ℕ) (hmq : m < q) : (∫ z, ∑ s ∈ Finset.range m,
        (Chart false false true (m-1-s) (l+s) z+Chart true false false (m-1-s) (l+s) z+
         Chart false true false (m-1-s) (l+s) z)) ≤ ((m:ℝ)*3)*E := by
      rw [integral_finsetSum _ (fun s _ => hI m s)]
      calc
        _ ≤ ∑ _ ∈ Finset.range m, 3*E := by
          apply Finset.sum_le_sum
          intro s _
          have h12 : Integrable (fun z => Chart false false true (m-1-s) (l+s) z +
              Chart true false false (m-1-s) (l+s) z) :=
            (hi false false true _ _).add (hi true false false _ _)
          rw [integral_add h12 (hi false true false (m-1-s) (l+s)),
            integral_add (hi false false true (m-1-s) (l+s)) (hi true false false (m-1-s) (l+s)),
            hchart,hchart,hchart]
          have a := (le_abs_self _).trans (hLong (Nat.zero_lt_of_lt hmq) (m-1-s) (l+s) (Nat.le_add_right ..)
            false false true (.inl rfl))
          have b := (le_abs_self _).trans (hLong (Nat.zero_lt_of_lt hmq) (m-1-s) (l+s) (Nat.le_add_right ..)
            true false false (.inr rfl))
          have c := (le_abs_self _).trans (hLong (Nat.zero_lt_of_lt hmq) (m-1-s) (l+s) (Nat.le_add_right ..)
            false true false (.inl rfl))
          linarith only [a,b,c]
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    have hlm : (∑ m ∈ Finset.range q, ∫ z, ∑ s ∈ Finset.range m,
        (Chart false false true (m-1-s) (l+s) z+Chart true false false (m-1-s) (l+s) z+
         Chart false true false (m-1-s) (l+s) z)) ≤ ∑ _ ∈ Finset.range q, ((q:ℝ)*3)*E := by
      apply Finset.sum_le_sum
      intro m hs
      have hmq : (m:ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hs).le
      exact (hm m (Finset.mem_range.mp hs)).trans (mul_le_mul_of_nonneg_right (by linarith) hE)
    exact (mul_le_mul_of_nonneg_left hlm (by norm_num)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring)
  calc
    _ ≤ (∫ z, angularMass (l+q) W z+3*M*angularPairs (l+q) W z+g z) := htotal
    _ = (∫ z, angularMass (l+q) W z)+3*M*(∫ z, angularPairs (l+q) W z)+(∫ z,g z) := by
      have hJ : Integrable (fun z => 3*M*angularPairs (l+q) W z) := hI₂.const_mul _
      have hIJ : Integrable (fun z => angularMass (l+q) W z+3*M*angularPairs (l+q) W z) :=
        hI₁.add hJ
      rw [integral_add hIJ hg,integral_add hI₁ hJ,integral_const_mul]
    _ ≤ _ := add_le_add (add_le_add hMass (mul_le_mul_of_nonneg_left hPair (by positivity))) hgB

end Favard.SignedTripleMain
