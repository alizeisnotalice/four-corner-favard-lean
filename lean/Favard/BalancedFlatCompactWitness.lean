import Favard.BalancedFlatCompactDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Compact positive profiles for the entire first closed flat-law cell. -/
namespace Favard.BalancedRows.FlatCompact

open Set

noncomputable section

def triangle (x : ℝ) : ℝ := max (1-|x|) 0
def cap : ℝ := 4^20
def floorValue : ℝ := (1/2)^20
def loss : ℝ := (2/3)*(1/2)^20
def lower (x : ℝ) : ℝ := min (f x) (cap*triangle x)
def upper (x : ℝ) : ℝ := if |x|≤1 then max (f x) floorValue else 0

theorem lower_nonneg (x : ℝ) : 0 ≤ lower x :=
  le_min (f_nonneg x) (mul_nonneg (by norm_num [cap]) (le_max_right _ _))

theorem upper_nonneg (x : ℝ) : 0 ≤ upper x := by
  unfold upper
  split
  · exact (f_nonneg x).trans (le_max_left _ _)
  · rfl

theorem lower_even (x : ℝ) : lower (-x)=lower x := by simp [lower,triangle,f_even]

theorem upper_even (x : ℝ) : upper (-x)=upper x := by simp [upper,f_even]

theorem lower_zero {x : ℝ} (hx : 1 ≤ |x|) : lower x=0 := by
  simp [lower,triangle,f_zero hx,max_eq_right (sub_nonpos.mpr hx)]

theorem upper_zero {x : ℝ} (hx : 1 < |x|) : upper x=0 :=
  ite_eq_right (not_le.mpr hx)

theorem upper_ge {x : ℝ} (hx : |x|≤1) : floorValue ≤ upper x := by
  rw [upper,ite_eq_left hx]
  exact le_max_right _ _

theorem upper_le (x : ℝ) : upper x ≤ 1 := by
  unfold upper
  split
  · exact max_le ((f_le x).trans (by norm_num)) (by norm_num [floorValue])
  · norm_num

theorem lower_tent_bound (x : ℝ) : lower x ≤ cap*triangle x := min_le_right _ _

theorem lower_ge_third {x : ℝ} (hx : |x|≤7/8) : 1/3 ≤ lower x := by
  unfold lower
  refine le_min (f_ge_third hx) ?_
  rw [triangle,max_eq_left (sub_nonneg.mpr (hx.trans (by norm_num)))]
  unfold cap
  norm_num
  linarith only [hx]

theorem lower_close (x : ℝ) : f x-loss ≤ lower x := by
  by_cases hout : 1≤|x|
  · rw [f_zero hout,lower_zero hout]
    norm_num [loss]
  have hin : 0 ≤ 1-|x| := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hout))
  by_cases hsmall : 1-|x|≤(1/4:ℝ)^20
  · have Vle := V_increment 20 (x:=0) (y:=2*(1-|x|))
      (by linarith only [hin]) (by linarith only [hsmall])
    rw [V_cdf.left 0 le_rfl,sub_zero] at Vle
    have hf : f x≤loss := mul_le_mul_of_nonneg_left Vle (by norm_num)
    exact (sub_nonpos.mpr hf).trans (lower_nonneg x)
  · have hcap : 1 ≤ cap*triangle x := by
      calc
        (1:ℝ) = cap*(1/4)^20 := by norm_num [cap]
        _ ≤ cap*(1-|x|) :=
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hsmall)) (by norm_num [cap])
        _ = cap*triangle x := by rw [triangle,max_eq_left hin]
    rw [lower,min_eq_left ((f_le x).trans (hcap.trans' (by norm_num)))]
    exact sub_le_self _ (by norm_num [loss])

theorem upper_close (x : ℝ) : f x ≤ upper x ∧ upper x ≤ f x+floorValue := by
  by_cases hx : |x|≤1
  · rw [upper,ite_eq_left hx]
    exact ⟨le_max_left _ _,max_le (le_add_of_nonneg_right (by norm_num [floorValue]))
      (le_add_of_nonneg_left (f_nonneg x))⟩
  · rw [upper_zero (lt_of_not_ge hx),f_zero (le_of_lt (lt_of_not_ge hx))]
    norm_num [floorValue]

private theorem tail_density {x : ℝ} (hx : 3/4≤x) :
    f (4*x-3)/2=f x := by
  have h := density_fixed x
  rwa [Q_tail 0 (fun _ hz => f_zero hz.le) hx (by norm_num) (by norm_num)] at h

theorem lower_tail {δ x : ℝ} (h₀ : 0≤δ) (hδ : δ≤1/4) (hx : 3/4≤x) :
    lower x ≤ Q δ lower x := by
  rw [Q_tail δ (fun _ h => lower_zero h.le) hx h₀ hδ]
  by_cases hout : 1≤x
  · rw [lower_zero (hout.trans (le_abs_self _))]
    exact div_nonneg (lower_nonneg _) (by norm_num)
  have hin : x≤1 := le_of_lt (lt_of_not_ge hout)
  have hy₀ : 0≤4*x-3 := by linarith only [hx]
  have hy₁ : 4*x-3≤1 := by linarith only [hin]
  have hx₀ : 0≤x := by linarith only [hx]
  have ht : triangle (4*x-3)=4*triangle x := by
    rw [triangle,triangle,abs_of_nonneg hy₀,abs_of_nonneg hx₀,
      max_eq_left (sub_nonneg.mpr hy₁),max_eq_left (sub_nonneg.mpr hin)]
    ring
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  change lower x*2 ≤ min (f (4*x-3)) (cap*triangle (4*x-3))
  refine le_min ?_ ?_
  · have he := tail_density hx
    have hl : lower x ≤ f x := min_le_left _ _
    linarith only [he,hl]
  · have hl := lower_tent_bound x
    rw [ht]
    have hnn : 0 ≤ lower x := lower_nonneg _
    linarith only [hl,hnn]

theorem upper_tail {δ x : ℝ} (h₀ : 0≤δ) (hδ : δ≤1/4) (hx : 3/4≤x) :
    Q δ upper x ≤ upper x := by
  rw [Q_tail δ (fun _ h => upper_zero h) hx h₀ hδ]
  by_cases hout : 1<x
  · rw [upper_zero (hout.trans_le (le_abs_self _)),upper_zero
      ((show 1<4*x-3 by linarith only [hout]).trans_le (le_abs_self _))]
    norm_num
  have hin : x≤1 := le_of_not_gt hout
  have hy₀ : 0≤4*x-3 := by linarith only [hx]
  have hy₁ : 4*x-3≤1 := by linarith only [hin]
  have hx₀ : 0≤x := by linarith only [hx]
  rw [show upper (4*x-3)=max (f (4*x-3)) floorValue by
      unfold upper; rw [ite_eq_left (by rwa [abs_of_nonneg hy₀])]]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply max_le
  · have he := tail_density hx
    have hf := (upper_close x).1
    linarith only [he,hf]
  · have he := upper_ge (x:=x) (by rwa [abs_of_nonneg hx₀])
    have hf : 0≤floorValue := by norm_num [floorValue]
    linarith only [he,hf]

theorem first_cell_lower {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤width) (x : ℝ) :
    (1-330/1000000:ℝ)*lower x ≤ Q δ lower x := by
  suffices h : ∀ y≥0, (1-330/1000000:ℝ)*lower y ≤ Q δ lower y by
    rcases le_total 0 x with hx|hx
    · exact h x hx
    · simpa only [lower_even,Q_even δ lower_even] using h (-x) (neg_nonneg.mpr hx)
  intro x hx
  by_cases htail : 3/4≤x
  · have hd : δ≤1/4 := by unfold width at hδ; norm_num at hδ; linarith only [hδ]
    have he := lower_tail h₀ hd htail
    exact (mul_le_of_le_one_left (lower_nonneg x) (by norm_num)).trans he
  have hxi : |x| ≤ 7/8 := by rw [abs_of_nonneg hx]; linarith only [lt_of_not_ge htail]
  have hd := (abs_le.mp (perturbation h₀ hδ x)).1
  have hc := Q_mono δ (fun z => lower_close z) x
  rw [show Q δ (fun z => f z-loss) x = Q δ f x-4*loss by
    simpa only [sub_eq_add_neg,mul_neg] using Q_shift_const δ (-loss) f x] at hc
  have hsmall : ripple/2+4*loss ≤ (330/1000000:ℝ)*(1/3:ℝ) := by norm_num [ripple,loss]
  have hh := hsmall.trans (mul_le_mul_of_nonneg_left (f_ge_third hxi)
    (show (0:ℝ)≤330/1000000 by norm_num))
  have hF : (1-330/1000000:ℝ)*f x ≤ Q δ lower x := by linarith only [hd,hc,hh]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hF

theorem first_cell_upper {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤width) (x : ℝ) :
    Q δ upper x ≤ (1+330/1000000:ℝ)*upper x := by
  suffices h : ∀ y≥0, Q δ upper y ≤ (1+330/1000000:ℝ)*upper y by
    rcases le_total 0 x with hx|hx
    · exact h x hx
    · simpa only [upper_even,Q_even δ upper_even] using h (-x) (neg_nonneg.mpr hx)
  intro x hx
  by_cases htail : 3/4≤x
  · have hd : δ≤1/4 := by unfold width at hδ; norm_num at hδ; linarith only [hδ]
    have he := upper_tail h₀ hd htail
    exact he.trans (le_mul_of_one_le_left (upper_nonneg x) (by norm_num))
  have hxi : |x| ≤ 7/8 := by rw [abs_of_nonneg hx]; linarith only [lt_of_not_ge htail]
  have hd := (abs_le.mp (perturbation h₀ hδ x)).2
  have hc := Q_mono δ (fun z => (upper_close z).2) x
  rw [Q_shift_const] at hc
  have hsmall : ripple/2+4*floorValue ≤ (330/1000000:ℝ)*(1/3:ℝ) := by norm_num [ripple,floorValue]
  have hh := hsmall.trans (mul_le_mul_of_nonneg_left (f_ge_third hxi)
    (show (0:ℝ)≤330/1000000 by norm_num))
  have hF : Q δ upper x ≤ (1+330/1000000:ℝ)*f x := by linarith only [hd,hc,hh]
  exact hF.trans (mul_le_mul_of_nonneg_left (upper_close x).1 (by norm_num))

theorem measurable_f : Measurable f := by
  have hm := V_cdf.mono.measurable
  have hc : Continuous (fun x : ℝ => 2*(1-|x|)) := by fun_prop
  exact measurable_const.mul (hm.comp hc.measurable)

theorem measurable_lower : Measurable lower := by
  have hc : Continuous triangle := by unfold triangle; fun_prop
  exact measurable_f.min (measurable_const.mul hc.measurable)

theorem measurable_upper : Measurable upper :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_f.max measurable_const) measurable_const

end

end Favard.BalancedRows.FlatCompact

#print axioms Favard.BalancedRows.FlatCompact.first_cell_lower
#print axioms Favard.BalancedRows.FlatCompact.first_cell_upper
