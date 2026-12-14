import Favard.RefinedMomentSmoothLaw
import Favard.RefinedMomentActive
import Favard.KernelDigits

/-! Uniform control of actual affine prefixes on angular bins. -/
noncomputable section
open MeasureTheory Set Finset
open scoped BoundedContinuousFunction
namespace Favard

private theorem transferDigit_bits' (z : ℝ) (a b : Fin 2) :
    transferDigit (3*z) (finProdFinEquiv (a,b)) =
      (1-z) * (3 * (a.val : ℝ)) + z * (3 * (b.val : ℝ)) := by
  fin_cases a <;> fin_cases b
  · change (0 : ℝ) = _
    norm_num
  · change 3*z = _
    norm_num
    ring
  · change 3 - 3*z = _
    norm_num
    ring
  · change (3 : ℝ) = _
    norm_num
    ring

private theorem transfer_difference_step (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer (3*z) f x = ∑ d : DifferenceDigit × DifferenceDigit,
      f (4*x+(1-z)*differenceDigit d.1+z*differenceDigit d.2) := by
  let e : DifferenceDigit × DifferenceDigit ≃ Fin 4 × Fin 4 :=
    (Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin 2) (Fin 2)).trans
      (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)
  unfold transfer
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  change f _ = f (4*x+transferDigit (3*z) (finProdFinEquiv (a,b))-
    transferDigit (3*z) (finProdFinEquiv (a',b')))
  congr 1
  rw [transferDigit_bits',transferDigit_bits']
  simp only [differenceDigit]
  ring

private abbrev PairedPrefix (k : ℕ) := Fin k → DifferenceDigit × DifferenceDigit

private theorem transfer_iterate_joint (k : ℕ) (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((transfer (3*z))^[k] f) x = ∑ w : PairedPrefix k,
      f ((x+(1-z)*differencePrefix (fun j => (w j).1)+
        z*differencePrefix (fun j => (w j).2))/kernelScale k) := by
  induction k generalizing x with
  | zero => simp [differencePrefix,kernelScale]
  | succ k ih =>
    rw [Function.iterate_succ_apply',transfer_difference_step]
    have hSum (g : PairedPrefix (k+1) → ℝ) :
        (∑ w, g w) = ∑ d : DifferenceDigit × DifferenceDigit, ∑ w : PairedPrefix k, g (Fin.cons d w) := by
      rw [← Fintype.sum_prod_type']
      exact ((Fin.consEquiv fun _ => DifferenceDigit × DifferenceDigit).sum_comp g).symm
    rw [hSum]
    simp_rw [ih,kernelScale_succ]
    refine sum_congr rfl fun d _ => sum_congr rfl fun w _ => ?_
    rw [show differencePrefix (fun j => ((Fin.cons d w : PairedPrefix (k+1)) j).1) =
        (differenceDigit d.1+differencePrefix (fun j => (w j).1))/4 by
          simp only [differencePrefix,Fin.cons_zero,Fin.tail_def,Fin.cons_succ],
      show differencePrefix (fun j => ((Fin.cons d w : PairedPrefix (k+1)) j).2) =
        (differenceDigit d.2+differencePrefix (fun j => (w j).2))/4 by
          simp only [differencePrefix,Fin.cons_zero,Fin.tail_def,Fin.cons_succ]]
    congr 1
    field_simp [ne_of_gt (kernelScale_pos k)]
    ring

/-- The affine spatial argument of an actual difference prefix. -/
def refinedPrefixArgument {k : ℕ} (p : DifferenceWord k × DifferenceWord k) (z : ℝ) : ℝ :=
  (kernelA p.1-(kernelA p.1+kernelB p.2)*z)/kernelScale k

theorem refinedPrefixArgument_affine {k : ℕ} (p : DifferenceWord k × DifferenceWord k) (z : ℝ) :
    refinedPrefixArgument p z =
      (-(kernelA p.1+kernelB p.2)/kernelScale k)*z + kernelA p.1/kernelScale k := by
  unfold refinedPrefixArgument
  ring

theorem refinedPrefixArgument_slope {k : ℕ} (p : DifferenceWord k × DifferenceWord k) :
    4/kernelScale k ≤ |-(kernelA p.1+kernelB p.2)/kernelScale k| ∧
      |-(kernelA p.1+kernelB p.2)/kernelScale k| ≤ 8/kernelScale k := by
  have ha := kernelA_mem_Icc p.1
  have hb := kernelB_mem_Icc p.2
  have h := kernelScale_pos k
  have hp : 0 ≤ kernelA p.1+kernelB p.2 := by linarith [ha.1,hb.1]
  rw [abs_div,abs_neg,abs_of_nonneg hp,abs_of_pos h]
  exact ⟨div_le_div_of_nonneg_right (by linarith [ha.1,hb.1]) h.le,
    div_le_div_of_nonneg_right (by linarith [ha.2,hb.2]) h.le⟩

theorem refinedPrefixArgument_close {k : ℕ} (p : DifferenceWord k × DifferenceWord k) {z w : ℝ}
    (h : |z-w| ≤ kernelScale k) :
    |refinedPrefixArgument p z-refinedPrefixArgument p w| ≤ 8 := by
  simp only [refinedPrefixArgument_affine]
  rw [show (-(kernelA p.1+kernelB p.2)/kernelScale k*z+kernelA p.1/kernelScale k)-
      (-(kernelA p.1+kernelB p.2)/kernelScale k*w+kernelA p.1/kernelScale k) =
        (-(kernelA p.1+kernelB p.2)/kernelScale k)*(z-w) by ring,abs_mul]
  exact (mul_le_mul (refinedPrefixArgument_slope p).2 h (abs_nonneg _)
    (div_nonneg (by norm_num) (kernelScale_pos k).le)).trans_eq
    (div_mul_cancel₀ _ (kernelScale_pos k).ne')

theorem refined_transfer_iterate_prefixes (k : ℕ) (z : ℝ) (f : ℝ → ℝ) :
    ((transfer (3*z))^[k] f) (3-6*z) =
      ∑ p : DifferenceWord k × DifferenceWord k, f (refinedPrefixArgument p z) := by
  rw [transfer_iterate_joint]
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => DifferenceDigit)
    (fun _ => DifferenceDigit)) _ _ ?_
  intro p
  change f _ = f ((kernelA (fun j => (p j).1)-
    (kernelA (fun j => (p j).1)+kernelB (fun j => (p j).2))*z)/kernelScale k)
  congr 1
  unfold kernelA kernelB
  ring

/-- Angular to slope coordinate inverse, always used on the compact angular window. -/
def refinedSlope (z : ℝ) : ℝ := z/(1-z)

theorem refinedSlope_band {z : ℝ} (h₁ : 1/3 ≤ z) (h₂ : z ≤ 1/2) :
    1/2 ≤ refinedSlope z ∧ refinedSlope z ≤ 1 := by
  unfold refinedSlope
  constructor
  · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem refinedSlope_inverse {z : ℝ} (h : z < 1) :
    refinedSlope z/(1+refinedSlope z) = z := by
  unfold refinedSlope
  have hh : 1-z ≠ 0 := by linarith
  field_simp [hh]
  <;> ring

theorem refinedSlope_shift {z : ℝ} (h : z < 1) : normShift (refinedSlope z) = 3*z := by
  rw [normShift,mul_div_assoc,refinedSlope_inverse h]

theorem refinedSlope_triangle {k : ℕ} {z : ℝ} (h₁ : 1/3 ≤ z) (h₂ : z ≤ 1/2) :
    energyIncrement k (refinedSlope z) = triangleKernel k z := by
  obtain ⟨ha,hb⟩ := refinedSlope_band h₁ h₂
  rw [energyIncrement_eq_triangleKernel k ha hb,refinedSlope_inverse (by linarith)]

theorem refinedSmoothRate_prefixes (ψ : ℝ →ᵇ ℝ) (k b : ℕ) {z : ℝ}
    (h₁ : 1/3 ≤ z) (h₂ : z ≤ 1/2) :
    refinedSmoothRate ψ (k+b) (refinedSlope z) =
      (1/4:ℝ)^(k+1)*∑ p : DifferenceWord k × DifferenceWord k,
        refinedSmoothProfile ψ b (refinedSlope z) (refinedPrefixArgument p z) := by
  let t := refinedSlope z
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans (refinedSlope_band h₁ h₂).1
  have he (x : ℝ) :
      refinedSmoothProfile ψ (k+b) t x =
      (1/4:ℝ)^k*((transfer (normShift t))^[k] (refinedSmoothProfile ψ b t)) x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [show k+1+b=k+b+1 by omega,refinedSmoothProfile_succ ψ (k+b) ht,
        funext ih,transfer_const_mul,Function.iterate_succ_apply',pow_succ]
      ring
  unfold refinedSmoothRate
  rw [he,refinedSlope_shift (by linarith),show 3-2*(3*z)=3-6*z by ring,
    refined_transfer_iterate_prefixes,pow_succ]
  ring

def refinedPrefixStrip (r x : ℝ) : ℝ := if |x| ≤ r then 1 else 0

private theorem strip_mono {r s : ℝ} (hrs : r ≤ s) : refinedPrefixStrip r ≤ refinedPrefixStrip s := by
  intro x
  unfold refinedPrefixStrip
  split <;> rename_i h
  · rw [ite_eq_left (h.trans hrs)]
  · split <;> norm_num

private theorem transfer_iterate_mono (u : ℝ) (n : ℕ) {f g : ℝ → ℝ} (h : f ≤ g) :
    ((transfer u)^[n] f) ≤ ((transfer u)^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact fun x => transfer_monotone u ih x

private theorem transfer_refinedPrefixStrip {u r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3) :
    transfer u (refinedPrefixStrip r) ≤ (fun x => 16*refinedPrefixStrip ((r+3)/4) x) := by
  intro x
  have hd (i : Fin 4) : 0 ≤ transferDigit u i ∧ transferDigit u i ≤ 3 := by
    fin_cases i
    · change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 3
      norm_num
    · change 0 ≤ u ∧ u ≤ 3
      exact ⟨hu,hu'⟩
    · change 0 ≤ 3-u ∧ 3-u ≤ 3
      constructor <;> linarith
    · change (0:ℝ) ≤ 3 ∧ (3:ℝ) ≤ 3
      norm_num
  have hterm (i j : Fin 4) :
      refinedPrefixStrip r (4*x+transferDigit u i-transferDigit u j) ≤ refinedPrefixStrip ((r+3)/4) x := by
    unfold refinedPrefixStrip
    split <;> rename_i h
    · have hh := abs_sub (4*x+transferDigit u i-transferDigit u j)
        (transferDigit u i-transferDigit u j)
      rw [show 4*x+transferDigit u i-transferDigit u j-(transferDigit u i-transferDigit u j)=4*x by ring,
        abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hh
      have hj : |transferDigit u i-transferDigit u j| ≤ 3 :=
        abs_le.mpr ⟨by linarith [(hd i).1,(hd j).2],by linarith [(hd i).2,(hd j).1]⟩
      rw [ite_eq_left (by linarith only [h,hh,hj])]
    · split <;> norm_num
  unfold transfer
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, refinedPrefixStrip ((r+3)/4) x :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = _ := by simp; ring

private theorem transfer_strip_two {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3) :
    ((transfer u)^[2] (refinedPrefixStrip 10)) ≤ (fun x => 256*refinedWideState x) := by
  intro x
  rw [Function.iterate_succ_apply',Function.iterate_one]
  have h := transfer_monotone u (transfer_refinedPrefixStrip (r := 10) hu hu') x
  simp only [transfer_const_mul] at h
  have hs := transfer_refinedPrefixStrip (r := ((10:ℝ)+3)/4) hu hu' x
  have hm : refinedPrefixStrip (((((10:ℝ)+3)/4)+3)/4) x ≤ refinedWideState x :=
    strip_mono (by norm_num) x
  linarith only [h,hs,hm]

/-- Rate lower bound on a compact angular window. -/
theorem refinedTriangle_floor (k : ℕ) {a z : ℝ} (ha : 1/3 < a) (haz : a ≤ z) (hz : z ≤ 1/2) :
    ((3*a-1)/2)*(1/3:ℝ)^k ≤ triangleKernel k z := by
  obtain ⟨hl,hu⟩ := refinedSlope_band (ha.le.trans haz) hz
  have h := energyIncrement_growth 0 k hl hu
  rw [zero_add,refinedSlope_triangle (k := k) (ha.le.trans haz) hz,energyIncrement_zero hl hu] at h
  apply le_trans _ h
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (refinedSlope z-1/2)/(1+refinedSlope z)=(3*z-1)/2 := by
    calc
      _ = (3*(refinedSlope z/(1+refinedSlope z))-1)/2 := by
        field_simp [show 1+refinedSlope z ≠ 0 by linarith]
        ring
      _ = _ := congrArg (fun q : ℝ => (3*q-1)/2) (refinedSlope_inverse (by linarith))
  rw [he]
  linarith

/-- The unconditioned active-prefix weight at the larger radius ten, controlled by the
original local rate. Two additional transfer steps suffice to recover radius two. -/
theorem refinedWidePrefixMass_bound {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) {z : ℝ}, a ≤ z → z ≤ 1/2 →
      (1/4:ℝ)^(k+1) * ∑ p : DifferenceWord k × DifferenceWord k,
        refinedPrefixStrip 10 (refinedPrefixArgument p z) ≤ C*triangleKernel k z := by
  let η := 3*a-1
  let ε := 2*η
  let L := 384/η+1/ε
  let C := max (12/η) (max 1 (144*L))
  have hη : 0 < η := by dsimp [η]; linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨C,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro k z haz hz
  have hband := refinedSlope_band (ha.le.trans haz) hz
  have ht := refinedTriangle_floor k ha haz hz
  have hD : 0 ≤ triangleKernel k z :=
    (show 0 ≤ η/2*(1/3:ℝ)^k from by positivity).trans ht
  have hC₀ : 12/η ≤ C := le_max_left _ _
  have hC₁ : 144*L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  cases k with
  | zero =>
    have he : ∑ p : DifferenceWord 0 × DifferenceWord 0, refinedPrefixStrip 10 (refinedPrefixArgument p z) ≤ 1 := by
      calc
        _ ≤ ∑ _ : DifferenceWord 0 × DifferenceWord 0, (1:ℝ) :=
          sum_le_sum fun p _ => by unfold refinedPrefixStrip; split <;> norm_num
        _ = _ := by norm_num [Fintype.card_prod,Fintype.card_fun]
    have hp := mul_le_mul_of_nonneg_right hC₀ hD
    have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 12/η)
    change 12/η*(η/2*(1/3:ℝ)^0) ≤ _ at hh
    rw [show 12/η*(η/2*(1/3:ℝ)^0)=6 by field_simp [hη.ne'] <;> ring] at hh
    norm_num
    linarith only [he,hp,hh]
  | succ k =>
    cases k with
    | zero =>
      have he : ∑ p : DifferenceWord 1 × DifferenceWord 1, refinedPrefixStrip 10 (refinedPrefixArgument p z) ≤ 16 := by
        calc
          _ ≤ ∑ _ : DifferenceWord 1 × DifferenceWord 1, (1:ℝ) :=
            sum_le_sum fun p _ => by unfold refinedPrefixStrip; split <;> norm_num
          _ = _ := by norm_num [Fintype.card_prod,Fintype.card_fun]
      have hp := mul_le_mul_of_nonneg_right hC₀ hD
      have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 12/η)
      change 12/η*(η/2*(1/3:ℝ)^1) ≤ _ at hh
      rw [show 12/η*(η/2*(1/3:ℝ)^1)=2 by field_simp [hη.ne'] <;> ring] at hh
      norm_num
      linarith only [he,hp,hh]
    | succ j =>
      let T := transfer (3*z)
      let x := 3-6*z
      have htwo := transfer_strip_two (u := 3*z) (by linarith) (by linarith)
      have hwide := transfer_iterate_mono (3*z) j htwo x
      have hmul : ∀ (n : ℕ) (y : ℝ),
          ((T^[n] (fun x => 256*refinedWideState x)) y) = 256*((T^[n] refinedWideState) y) := by
        intro n
        induction n with
        | zero => intro y; rfl
        | succ n ih =>
          intro y
          rw [Function.iterate_succ_apply',funext ih,Function.iterate_succ_apply']
          exact transfer_const_mul _ _ _ _
      change (T^[j] (T^[2] (refinedPrefixStrip 10))) x ≤ _ at hwide
      rw [← Function.iterate_add_apply,hmul] at hwide
      have hw := refined_wide_active_le_tent (u := 3*z) (x := x) hη
        (by dsimp [η]; linarith) (by linarith) hε
        (by dsimp [x,ε,η]; rw [abs_of_nonneg (by linarith)]; linarith) j
      have hscale : (1/4:ℝ)^(j+1+1+1)*256 = 16*(1/4:ℝ)^(j+1) := by
        rw [pow_succ,pow_succ]
        ring
      have hg := energyIncrement_growth j 2 hband.1 hband.2
      rw [refinedSlope_triangle (k := j) (ha.le.trans haz) hz,
        refinedSlope_triangle (k := j+2) (ha.le.trans haz) hz] at hg
      have hn : 0 ≤ L := by dsimp [L]; positivity
      have he := triangleKernel_eq_transfer j z
      rw [← refined_transfer_iterate_prefixes]
      change (1/4:ℝ)^(j+1+1+1)*(T^[j+2] (refinedPrefixStrip 10)) x ≤ _
      calc
        _ ≤ (1/4:ℝ)^(j+1+1+1)*(256*((T^[j] refinedWideState) x)) :=
          mul_le_mul_of_nonneg_left hwide (by positivity)
        _ ≤ (1/4:ℝ)^(j+1+1+1)*(256*(L*((T^[j] tent) x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity)
        _ = 16*L*triangleKernel j z := by
          change triangleKernel j z = (1/4:ℝ)^(j+1)*(T^[j] tent) x at he
          rw [he,← mul_assoc,← mul_assoc,hscale]
          ring
        _ ≤ (144*L)*triangleKernel (j+2) z := by
          have h := mul_le_mul_of_nonneg_right hg (show 0 ≤ 144*L by positivity)
          norm_num at h
          nlinarith only [h]
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hD

/-- On bins of length at most `4^{-k}`, actual rates are uniformly comparable
with their value at the center. -/
theorem refinedTriangle_near {a : ℝ} (ha : 1/3 < a) (ha' : a ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) {z w : ℝ}, a ≤ w → w ≤ 1/2 → |z-w| ≤ kernelScale k →
      triangleKernel k z ≤ C*triangleKernel k w := by
  obtain ⟨C,hC,hP⟩ := refinedWidePrefixMass_bound ha ha'
  refine ⟨C,hC,?_⟩
  intro k z w hw₁ hw₂ hzw
  rw [triangleKernel_eq_transfer,refined_transfer_iterate_prefixes]
  apply le_trans _ (hP k hw₁ hw₂)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
  by_cases h : |refinedPrefixArgument p z| ≤ 1
  · have hh := abs_add_le (refinedPrefixArgument p z) (-(refinedPrefixArgument p z-refinedPrefixArgument p w))
    rw [show refinedPrefixArgument p z + -(refinedPrefixArgument p z-refinedPrefixArgument p w) =
      refinedPrefixArgument p w by ring,abs_neg] at hh
    have hs := refinedPrefixArgument_close p hzw
    have hp : |refinedPrefixArgument p w| ≤ 10 := by linarith only [hh,h,hs]
    simp only [refinedPrefixStrip,ite_eq_left hp,tent]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  · rw [tent,max_eq_right (by linarith [lt_of_not_ge h])]
    unfold refinedPrefixStrip
    split <;> norm_num

end Favard
