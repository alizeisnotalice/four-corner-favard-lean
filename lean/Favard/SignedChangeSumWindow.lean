import Favard.SignedChangeFreeze

/-! Freezing the fine pulse produces an interior error and two short
windows of fine starts at the boundary slopes. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

set_option maxHeartbeats 900000

def changeScale (k : ℕ) : ℝ := 1/(4:ℝ)^k
def changeMesh (k i : ℕ) : ℝ := (i:ℝ)/(4:ℝ)^k

theorem changeScale_pos (k : ℕ) : 0 < changeScale k := by unfold changeScale; positivity

private theorem scale_mem (k : ℕ) : changeScale k ∈ Icc (0:ℝ) 1 :=
  ⟨(changeScale_pos _).le,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩

def changeSumTerm (l m i j : ℕ) (u v : ℝ) (g : ℝ → ℝ) (c r C R : ℝ) : ℝ :=
  let s := changeScale l
  let z := changeScale m
  let e := prefixCoeff l i
  let E := prefixCoeff m j
  let P := changeChartSlope (changeMesh l i) (changeMesh m j) e E s z c C r R
  s*z*P^2/changeDenom e E s z r R * (Ioc u v).indicator g P

def changeFrozenTerm (l m i j : ℕ) (u v : ℝ) (g : ℝ → ℝ) (c r : ℝ) : ℝ :=
  let s := changeScale l
  let z := changeScale m
  let e := prefixCoeff l i
  let E := prefixCoeff m j
  let D := 4-e-E-s*r
  let P := (changeMesh l i + changeMesh m j + s*c)/D
  s*z*P^2/D * (Ioc u v).indicator g P

def changeBoundaryCenter (l i : ℕ) (c r w : ℝ) : ℝ :=
  4*w-changePosition (changeMesh l i) (prefixCoeff l i) (changeScale l) c r w

def changeBoundaryWords (l m i : ℕ) (c r w : ℝ) : Finset ℕ :=
  startsInWindow m (signedSlope w) (changeBoundaryCenter l i c r w-12*changeScale m)
    (24*changeScale m)

private theorem coarseDen_bounds {e E s r : ℝ} (he : |e| ≤ 2/3) (hE : |E| ≤ 2/3)
    (hs : s ∈ Icc (0:ℝ) 1) (hr : |r| ≤ 1/2) : 4-e-E-s*r ∈ Icc (1:ℝ) 6 := by
  have h : |s*r| ≤ 1*(1/2:ℝ) := by rw [abs_mul,abs_of_nonneg hs.1]; gcongr; exact hs.2
  obtain ⟨he1,he2⟩ := abs_le.mp he; obtain ⟨hE1,hE2⟩ := abs_le.mp hE
  constructor <;> linarith only [he1,he2,hE1,hE2,(abs_le.mp h).1,(abs_le.mp h).2]

private theorem boundary_mem {l m i j : ℕ} {w c r p₀ : ℝ} (hw : w ∈ Icc (0:ℝ) (1/4))
    (hj : j < 4^m) (hr : |r| ≤ 1/2)
    (h₀ : p₀ = (changeMesh l i + changeMesh m j + changeScale l*c)/
      (4-prefixCoeff l i-prefixCoeff m j-changeScale l*r))
    (hnear : |p₀-w| ≤ 2*changeScale m) : j ∈ changeBoundaryWords l m i c r w := by
  let D := 4-prefixCoeff l i-prefixCoeff m j-changeScale l*r
  have hD := coarseDen_bounds (prefixCoeff_two_thirds l i) (prefixCoeff_two_thirds m j) (scale_mem l) hr
  have hp := (eq_div_iff (show D ≠ 0 by dsimp [D]; linarith only [hD.1])).mp h₀
  have H := signedSlope_spec hw.1 hw.2
  have he : prefixStart m j (signedSlope w) = changeMesh m j + prefixCoeff m j*w := by
    rw [prefixStart_eq_tileStart m j hj (by linarith only [H.1]),tileStart,H.2.2]
    simp [changeMesh]
  have eqn : prefixStart m j (signedSlope w) - changeBoundaryCenter l i c r w = (p₀-w)*D := by
    rw [he,changeBoundaryCenter,changePosition]
    linarith only [show p₀*D = _ from hp]
  have hD' : |D| ≤ 6 := by rw [abs_of_nonneg (by dsimp [D]; linarith only [hD.1])]; exact hD.2
  have hbnd : |prefixStart m j (signedSlope w)-changeBoundaryCenter l i c r w| ≤ 12*changeScale m := by
    rw [eqn,abs_mul]
    exact (mul_le_mul hnear hD' (abs_nonneg _) (by positivity [changeScale_pos m])).trans_eq (by ring)
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,?_,?_⟩ <;>
    linarith only [(abs_le.mp hbnd).1,(abs_le.mp hbnd).2]

/-- At a boundary slope w the number of fine labels is uniform in the
coarse label and segment coordinate. All multiplicities are retained. -/
theorem changeBoundaryWords_card {l m i : ℕ} {b w c r : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hw : w ∈ Icc b (2*b)) (hc : 1/4 ≤ c) (hr : |r| ≤ 1/2)
    (hz : changeScale m ≤ 32*b) :
    ((changeBoundaryWords l m i c r w).card : ℝ) ≤ 24576 * Real.sqrt (b*(4:ℝ)^m) := by
  have hwp : 0 ≤ w := hb.le.trans hw.1
  have hwu : w ≤ 1/4 := by linarith only [hw.2,hb']
  have hslope := signedSlope_spec hwp hwu
  have hscale := changeScale_pos l
  have hC : 0 ≤ c+w*r := by
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hwp
    linarith only [hh,hc,hwu]
  have he := mul_le_mul_of_nonneg_right (abs_le.mp (prefixCoeff_two_thirds l i)).1 hwp
  have hmesh : 0 ≤ changeMesh l i := by unfold changeMesh; positivity
  have hcenter : changeBoundaryCenter l i c r w ≤ 10*b := by
    unfold changeBoundaryCenter changePosition
    linarith only [he,hmesh,mul_nonneg hscale.le hC,hw.2,hb]
  have h := startsInWindow_endpoint_bound m hslope.1 hslope.2.1 hb (C:=512)
    (q:=changeBoundaryCenter l i c r w-12*changeScale m) (w:=24*changeScale m)
    (by positivity [changeScale_pos m]) (by norm_num) hz (by
      change 24*(1/(4:ℝ)^m) ≤ _
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (by change _+changeScale m ≤ _; linarith only [hcenter,hz,hb])
  have hroot : Real.sqrt (32+4*512) ≤ 47 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  linarith only [hroot]

/-- Membership indicators in the error estimate depend on the coarse
coordinate. They do not depend on either coordinate of the fine segment. -/
theorem changeSum_freeze_bound {l m i j : ℕ} {b u v c r C R : ℝ} {g : ℝ → ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    (hj : j < 4^m) (hr : |r| ≤ 1/2) (hC : |C| ≤ 1) (hR : |R| ≤ 1/2)
    (hg : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |changeSumTerm l m i j u v g c r C R-changeFrozenTerm l m i j u v g c r| ≤
      changeScale l*changeScale m*(18*b*changeScale m +
        (if j ∈ changeBoundaryWords l m i c r u then 4*b^2 else 0) +
        (if j ∈ changeBoundaryWords l m i c r v then 4*b^2 else 0)) := by
  classical
  let s := changeScale l
  let z := changeScale m
  let B := changeMesh l i+changeMesh m j+s*c
  let D := 4-prefixCoeff l i-prefixCoeff m j-s*r
  let p := (B+z*C)/(D-z*R)
  let p₀ := B/D
  let I := Ioc u v
  have hz : 0 ≤ z := (changeScale_pos _).le
  have hs : 0 ≤ s := (changeScale_pos _).le
  have hD := coarseDen_bounds (prefixCoeff_two_thirds l i) (prefixCoeff_two_thirds m j) (scale_mem l) hr
  have hD' : 1 ≤ D-z*R := (show (1:ℝ) ≤ 5/3 by norm_num).trans
    (changeDenom_lower (prefixCoeff_two_thirds l i) (prefixCoeff_two_thirds m j) (scale_mem l) (scale_mem m) hr hR)
  have hI : I ⊆ Icc b (2*b) := fun x hx => ⟨hu.trans hx.1.le,hx.2.trans hv⟩
  have hdist (h : p ∈ I ∨ p₀ ∈ I) : |p-p₀| ≤ 2*z :=
    change_freeze_displacement hb hb' hz hC hR hD.1 hD' rfl rfl (h.imp (fun hp => hI hp) (fun hp => hI hp))
  let U := changeBoundaryWords l m i c r u
  let V := changeBoundaryWords l m i c r v
  have hcross (h : ¬(p ∈ I ↔ p₀ ∈ I)) (hh : p ∈ I ∨ p₀ ∈ I) : j ∈ U ∨ j ∈ V := by
    have hnear := change_freeze_cross_boundary (hdist hh) h
    exact hnear.imp (boundary_mem ⟨by linarith,by linarith⟩ hj hr rfl) (boundary_mem ⟨by linarith,by linarith⟩ hj hr rfl)
  have hcost (h : j ∈ U ∨ j ∈ V) : 4*b^2 ≤
      (if j ∈ U then 4*b^2 else 0)+(if j ∈ V then 4*b^2 else 0) := by
    rcases h with h|h <;> simp [h] <;> split <;> nlinarith only [sq_nonneg b]
  have hbnd {x d : ℝ} (hx : x ∈ I) (hd : 1 ≤ d) : |g x*x^2/d| ≤ 4*b^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_nonneg (by linarith : 0 ≤ d),
      div_le_iff₀ (by linarith)]
    calc
      _ ≤ x^2 := mul_le_of_le_one_left (sq_nonneg _) (hg _ hx)
      _ ≤ (2*b)^2 := pow_le_pow_left₀ (hb.le.trans (hI hx).1) (hI hx).2 2
      _ ≤ 4*b^2*d := by nlinarith only [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hd)]
  have hdiff : |(I.indicator g p)*p^2/(D-z*R) - (I.indicator g p₀)*p₀^2/D| ≤
      18*b*z + (if j ∈ U then 4*b^2 else 0) + (if j ∈ V then 4*b^2 else 0) := by
    by_cases h₁ : p ∈ I <;> by_cases h₂ : p₀ ∈ I
    · rw [indicator_of_mem h₁,indicator_of_mem h₂]
      have h := change_freeze_interior hb hb' hz hR hD.1 hD' (hI h₁) (hI h₂) (hdist (Or.inl h₁)) (hg _ h₂)
        (hLip _ h₁ _ h₂)
      exact h.trans (by split <;> split <;> nlinarith only [sq_nonneg b])
    · rw [indicator_of_mem h₁,indicator_of_notMem h₂,zero_mul,zero_div,sub_zero]
      have h := hcost (hcross (fun hh => h₂ (hh.mp h₁)) (.inl h₁))
      linarith only [hbnd h₁ hD',h,mul_nonneg hb.le hz]
    · rw [indicator_of_notMem h₁,indicator_of_mem h₂,zero_mul,zero_div,zero_sub,abs_neg]
      have h := hcost (hcross (fun hh => h₁ (hh.mpr h₂)) (.inr h₂))
      linarith only [hbnd h₂ hD.1,h,mul_nonneg hb.le hz]
    · rw [indicator_of_notMem h₁,indicator_of_notMem h₂,zero_mul,zero_mul,zero_div,zero_div,sub_zero,abs_zero]
      split <;> split <;> nlinarith only [sq_nonneg b,mul_nonneg hb.le hz]
  change |s*z*p^2/(D-z*R)*(I.indicator g p)-s*z*p₀^2/D*(I.indicator g p₀)| ≤ _
  rw [show s*z*p^2/(D-z*R)*(I.indicator g p)-s*z*p₀^2/D*(I.indicator g p₀) =
      (s*z)*((I.indicator g p)*p^2/(D-z*R) - (I.indicator g p₀)*p₀^2/D) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg hs hz)]
  exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg hs hz)

end Favard
