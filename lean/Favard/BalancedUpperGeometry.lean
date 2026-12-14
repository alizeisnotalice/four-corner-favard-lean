import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Favard.BalancedUpperVals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Real interpolation on the 1727–1728 parameter strip. -/
namespace Favard.BalancedRows

open Set

noncomputable section

/- The local interpolation primitive is the one used by Favard.SplineGrid.
It is kept here with only the real-floor imports so the production wall proof
can replay without importing the projection and energy development. -/
private def knotBlend (t a b : ℝ) := (1-t)*a+t*b

/-- Interpolate the values on all integer knots, using the two adjacent knots. -/
def knotSpline (w : ℤ → ℝ) (x : ℝ) : ℝ :=
  knotBlend (x-(⌊x⌋:ℤ)) (w ⌊x⌋) (w (⌊x⌋+1))

@[simp] theorem knotSpline_int (w : ℤ → ℝ) (k : ℤ) : knotSpline w k = w k := by
  simp [knotSpline, knotBlend]

/-- The closed-cell formula includes both grid walls. -/
theorem knotSpline_cell (w : ℤ → ℝ) (k : ℤ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    knotSpline w (k+t) = (1-t)*w k+t*w (k+1) := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · have hf : ⌊(k:ℝ)+t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith⟩
    simp [knotSpline, hf, knotBlend]
  · rw [← Int.cast_one, ← Int.cast_add, knotSpline_int]; norm_num

private theorem knotSpline_cell_at (w : ℤ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k:ℝ) ((k:ℝ)+1)) :
    knotSpline w x = (1-(x-k))*w k + (x-k)*w (k+1) := by
  convert knotSpline_cell w k (t := x-k) ⟨by linarith [hx.1], by linarith [hx.2]⟩ using 2
  ring

theorem knotSpline_even (w : ℤ → ℝ) (hw : ∀ k, w (-k) = w k) (x : ℝ) :
    knotSpline w (-x) = knotSpline w x := by
  let k := ⌊x⌋
  have ha : (k:ℝ) ≤ x := Int.floor_le x
  have hb : x ≤ (k:ℝ)+1 := (Int.lt_floor_add_one x).le
  rw [knotSpline_cell_at w k ⟨ha,hb⟩, knotSpline_cell_at w (-(k+1)) (x := -x) (by
    push_cast; constructor <;> linarith)]
  rw [show -(k+1)+1 = -k by ring, hw, hw]
  push_cast
  ring

def mix (t x y : ℝ) : ℝ := (1-t)*x+t*y

def mixFour (t a x₀ x₁ y₀ y₁ : ℝ) : ℝ := mix t (mix a x₀ x₁) (mix a y₀ y₁)

theorem mix_le {t a b c d : ℝ} (ht : t ∈ Icc 0 1) (h₁ : a ≤ c) (h₂ : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)

theorem mix_self (t v : ℝ) : mix t v v = v := by unfold mix; ring

theorem mix_mem {t x y l u : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) : mix t x y ∈ Icc l u := by
  refine ⟨?_,?_⟩
  · simpa only [mix_self] using mix_le ht hx.1 hy.1
  · simpa only [mix_self] using mix_le ht hx.2 hy.2

theorem mix_eq_left_of_gt {t l x y : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : l ≤ x) (hy : l ≤ y) (he : mix t x y = l) : x = l ∧ y = l := by
  unfold mix at he
  refine ⟨le_antisymm ?_ hx, le_antisymm ?_ hy⟩
  · by_contra! h
    have h₁ := mul_pos (sub_pos.mpr ht') (sub_pos.mpr h)
    have h₂ := mul_nonneg ht.le (sub_nonneg.mpr hy)
    nlinarith only [he,h₁,h₂]
  · by_contra! h
    have h₁ := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hx)
    have h₂ := mul_pos ht (sub_pos.mpr h)
    nlinarith only [he,h₁,h₂]

theorem mix_eq_right_of_lt {t u x y : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : x ≤ u) (hy : y ≤ u) (he : mix t x y = u) : x = u ∧ y = u := by
  have h : mix t (-x) (-y) = -u := by rw [← he]; unfold mix; ring
  have hh := mix_eq_left_of_gt ht ht' (neg_le_neg hx) (neg_le_neg hy) h
  exact ⟨neg_injective hh.1,neg_injective hh.2⟩

def unit (k : ℤ) : Set ℝ := Icc (k:ℝ) ((k:ℝ)+1)

theorem knotSpline_in_unit (w : ℤ → ℝ) {k : ℤ} {y : ℝ} (hy : y ∈ unit k) :
    knotSpline w y = mix (y-k) (w k) (w (k+1)) := by
  have h : y-(k:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr hy.1, by linarith only [hy.2]⟩
  have hh := knotSpline_cell w k h
  rw [show (k:ℝ)+(y-k) = y by ring] at hh
  exact hh

theorem knotSpline_mix (w : ℤ → ℝ) {k : ℤ} {t x y : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ unit k) (hy : y ∈ unit k) :
    knotSpline w (mix t x y) = mix t (knotSpline w x) (knotSpline w y) := by
  rw [knotSpline_in_unit w (mix_mem ht hx hy), knotSpline_in_unit w hx, knotSpline_in_unit w hy]
  simp only [mix]
  ring

theorem knotSpline_nonneg (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) (x : ℝ) :
    0 ≤ knotSpline w x := by
  let k := ⌊x⌋
  have hx : x ∈ unit k := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have ht : x-(k:ℝ) ∈ Icc 0 1 := ⟨sub_nonneg.mpr hx.1, by linarith only [hx.2]⟩
  rw [knotSpline_in_unit w hx]
  simpa only [mix_self] using mix_le ht (hw k) (hw (k+1))

/-- The spline keeps its positive ordinates at the two outer knots. -/
def closedSpline (M : ℤ) (w : ℤ → ℝ) (y : ℝ) : ℝ :=
  if |y| ≤ (M:ℝ) then knotSpline w y else 0

theorem closedSpline_nonneg (M : ℤ) (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) (x : ℝ) :
    0 ≤ closedSpline M w x := by
  by_cases h : |x| ≤ (M:ℝ)
  · simpa [closedSpline,h] using knotSpline_nonneg w hw x
  · simp [closedSpline,h]

theorem unit_inside {k M : ℤ} (hlo : -M ≤ k) (hhi : k+1 ≤ M) {x : ℝ}
    (hx : x ∈ unit k) : |x| ≤ (M:ℝ) := by
  have hl : -(M:ℝ) ≤ k := by exact_mod_cast hlo
  have hr : (k:ℝ)+1 ≤ M := by exact_mod_cast hhi
  exact abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hr⟩

/-- On one unit interval either the cutoff spline is affine or it is zero
away from a possible positive value at an endpoint. -/
theorem closedSpline_mix_le (M : ℤ) (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) {k : ℤ}
    {t x y : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ unit k) (hy : y ∈ unit k) :
    closedSpline M w (mix t x y) ≤ mix t (closedSpline M w x) (closedSpline M w y) := by
  by_cases ht₀ : t = 0
  · simp [ht₀,mix]
  by_cases ht₁ : t = 1
  · simp [ht₁,mix]
  have ht₀' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  have ht₁' : t < 1 := lt_of_le_of_ne ht.2 ht₁
  have hv : mix t x y ∈ unit k := mix_mem ht hx hy
  by_cases hs : |mix t x y| ≤ (M:ℝ)
  · by_cases hlo : -M ≤ k
    · by_cases hhi : k+1 ≤ M
      · simp only [closedSpline, ite_eq_left hs, ite_eq_left (unit_inside hlo hhi hx),
          ite_eq_left (unit_inside hlo hhi hy), knotSpline_mix w ht hx hy, le_refl]
      · have h : (M:ℝ) ≤ k := by exact_mod_cast (show M ≤ k by omega)
        have he : mix t x y = M := le_antisymm (abs_le.mp hs).2 (h.trans hv.1)
        obtain ⟨h₁,h₂⟩ := mix_eq_left_of_gt ht₀' ht₁' (h.trans hx.1) (h.trans hy.1) he
        simp only [h₁,h₂,mix_self,le_refl]
    · have h : (k:ℝ)+1 ≤ -(M:ℝ) := by exact_mod_cast (show k+1 ≤ -M by omega)
      have he : mix t x y = -(M:ℝ) := le_antisymm (hv.2.trans h) (abs_le.mp hs).1
      obtain ⟨h₁,h₂⟩ := mix_eq_right_of_lt ht₀' ht₁' (hx.2.trans h) (hy.2.trans h) he
      simp only [h₁,h₂,mix_self,le_refl]
  · rw [closedSpline,ite_eq_right hs]
    simpa only [mix_self] using mix_le ht (closedSpline_nonneg M w hw x) (closedSpline_nonneg M w hw y)

/-- The six break lines within a period of twelve units. -/
def stripLine (t : ℝ) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => t
  | 2 => 2*t
  | 3 => 12-2*t
  | 4 => 12-t
  | _ => 12

theorem stripLine_mix (t : ℝ) (i : Fin 6) :
    stripLine t i = mix t (stripLine 0 i) (stripLine 1 i) := by
  fin_cases i <;> norm_num [stripLine,mix] <;> ring

theorem stripLine_bounds {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin 6) :
    stripLine t i ∈ Icc 0 12 := by
  fin_cases i <;> norm_num [stripLine,Set.mem_Icc] <;>
    constructor <;> linarith only [ht.1,ht.2]

/-- The chosen adjacent lines and their convex weight. -/
theorem stripChart {t w : ℝ} (_ht : t ∈ Icc 0 1) (hw : w ∈ Icc 0 12) :
    ∃ (i : Fin 5) (a : ℝ), a ∈ Icc 0 1 ∧
      w = mix a (stripLine t i.castSucc) (stripLine t i.succ) := by
  have hcell : ∃ i : Fin 5, w ∈ Icc (stripLine t i.castSucc) (stripLine t i.succ) := by
    by_cases h₀ : w ≤ t
    · exact ⟨0,by simpa [stripLine] using And.intro hw.1 h₀⟩
    by_cases h₁ : w ≤ 2*t
    · exact ⟨1,by simpa [stripLine] using And.intro (le_of_not_ge h₀) h₁⟩
    by_cases h₂ : w ≤ 12-2*t
    · exact ⟨2,by simpa [stripLine] using And.intro (le_of_not_ge h₁) h₂⟩
    by_cases h₃ : w ≤ 12-t
    · exact ⟨3,by simpa [stripLine] using And.intro (le_of_not_ge h₂) h₃⟩
    exact ⟨4,by simpa [stripLine] using And.intro (le_of_not_ge h₃) hw.2⟩
  obtain ⟨i,hi⟩ := hcell
  let l := stripLine t i.castSucc
  let u := stripLine t i.succ
  change l ≤ w ∧ w ≤ u at hi
  by_cases he : l=u
  · have hh : w=l := le_antisymm (by simpa only [← he] using hi.2) hi.1
    exact ⟨i,0,⟨by norm_num,by norm_num⟩,by simpa [mix,l,u] using hh⟩
  have hp : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (hi.1.trans hi.2) he)
  let a := (w-l)/(u-l)
  have ha : a ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hi.1) hp.le,
    (div_le_one hp).mpr (by linarith only [hi.2])⟩
  refine ⟨i,a,ha,?_⟩
  change w = mix a l u
  rw [show mix a l u = l+a*(u-l) by unfold mix; ring]
  rw [show a*(u-l) = w-l by dsimp [a]; exact div_mul_cancel₀ _ hp.ne']
  ring

/-- The image of a strip polygon lies within one integer spline interval.
Both edges have the same bound, including their endpoint limits. -/
def stripUnit (c : ℤ) (i : Fin 5) : ℤ :=
  if 0 ≤ c ∧ (i.val:ℤ) < c then -1
  else if c < 0 ∧ 5+c ≤ (i.val:ℤ) then 1 else 0

theorem stripLine_unit {c : ℤ} (hc : -2 ≤ c) (hc' : c ≤ 2) (i : Fin 5)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (stripLine t i.castSucc - c*t)/12 ∈ unit (stripUnit c i) ∧
    (stripLine t i.succ - c*t)/12 ∈ unit (stripUnit c i) := by
  interval_cases c <;> fin_cases i <;>
    norm_num [stripUnit,stripLine,unit,Set.mem_Icc,Fin.castSucc,Fin.succ] <;>
    repeat' (first | apply And.intro | linarith only [ht.1,ht.2])

def cornerX (k : ℕ) (t : ℝ) (i : Fin 6) : ℝ := 12*(k:ℝ)+stripLine t i

def chartAverage (k : ℕ) (i : Fin 5) (t a : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  mixFour t a (f 1728 (cornerX k 0 i.castSucc)) (f 1728 (cornerX k 0 i.succ))
    (f 1727 (cornerX k 1 i.castSucc)) (f 1727 (cornerX k 1 i.succ))

theorem chartAverage_mono (k : ℕ) (i : Fin 5) {t a : ℝ} (ht : t ∈ Icc 0 1)
    (ha : a ∈ Icc 0 1) {f g : ℝ → ℝ → ℝ}
    (h₀₀ : f 1728 (cornerX k 0 i.castSucc) ≤ g 1728 (cornerX k 0 i.castSucc))
    (h₀₁ : f 1728 (cornerX k 0 i.succ) ≤ g 1728 (cornerX k 0 i.succ))
    (h₁₀ : f 1727 (cornerX k 1 i.castSucc) ≤ g 1727 (cornerX k 1 i.castSucc))
    (h₁₁ : f 1727 (cornerX k 1 i.succ) ≤ g 1727 (cornerX k 1 i.succ)) :
    chartAverage k i t a f ≤ chartAverage k i t a g :=
  mix_le ht (mix_le ha h₀₀ h₀₁) (mix_le ha h₁₀ h₁₁)

theorem chartAverage_add (k : ℕ) (i : Fin 5) (t a : ℝ) (f g : ℝ → ℝ → ℝ) :
    chartAverage k i t a (fun U X => f U X+g U X) =
      chartAverage k i t a f + chartAverage k i t a g := by
  unfold chartAverage mixFour mix
  ring

theorem chartAverage_mul (k : ℕ) (i : Fin 5) (t a C : ℝ) (f : ℝ → ℝ → ℝ) :
    chartAverage k i t a (fun U X => C * f U X) = C * chartAverage k i t a f := by
  unfold chartAverage mixFour mix
  ring

private theorem corner_in_shift_unit (k : ℕ) (i : Fin 5)
    {c : ℤ} (hc : -2 ≤ c) (hc' : c ≤ 2) (o : ℤ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (cornerX k s i.castSucc + c*(1728-s)+12*o)/12 ∈ unit ((k:ℤ)+144*c+o+stripUnit c i) ∧
    (cornerX k s i.succ + c*(1728-s)+12*o)/12 ∈ unit ((k:ℤ)+144*c+o+stripUnit c i) := by
  have h := stripLine_unit hc hc' i hs
  rcases h with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  simp only [Set.mem_Icc,unit,cornerX,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
    ⟨by linarith only [h₃], by linarith only [h₄]⟩⟩

theorem shift_eq_chartAverage (k : ℕ) (i : Fin 5) {t a w : ℝ}
    (hw : w = mix a (stripLine t i.castSucc) (stripLine t i.succ)) (c o : ℤ) :
    (12*(k:ℝ)+w+c*(1728-t)+12*o)/12 =
      chartAverage k i t a (fun U X => (X+c*U+12*o)/12) := by
  rw [hw,stripLine_mix t i.castSucc,stripLine_mix t i.succ]
  unfold chartAverage mixFour mix cornerX
  ring

theorem closedSpline_mixFour_le (M : ℤ) (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    {t a : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1) {j : ℤ}
    {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : x₀ ∈ unit j) (hx₁ : x₁ ∈ unit j)
    (hy₀ : y₀ ∈ unit j) (hy₁ : y₁ ∈ unit j) :
    closedSpline M w (mixFour t a x₀ x₁ y₀ y₁) ≤
      mixFour t a (closedSpline M w x₀) (closedSpline M w x₁)
        (closedSpline M w y₀) (closedSpline M w y₁) := by
  unfold mixFour
  exact (closedSpline_mix_le M w hw ht (mix_mem ha hx₀ hx₁) (mix_mem ha hy₀ hy₁)).trans
    (mix_le ht (closedSpline_mix_le M w hw ha hx₀ hx₁) (closedSpline_mix_le M w hw ha hy₀ hy₁))

theorem shiftedSpline_le_average (M : ℤ) (v : ℤ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (k : ℕ) (i : Fin 5) {t a w : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1)
    (hw : w = mix a (stripLine t i.castSucc) (stripLine t i.succ))
    {c : ℤ} (hc : -2 ≤ c) (hc' : c ≤ 2) (o : ℤ) :
    closedSpline M v ((12*(k:ℝ)+w+c*(1728-t)+12*o)/12) ≤
      chartAverage k i t a (fun U X => closedSpline M v ((X+c*U+12*o)/12)) := by
  have h₀ := corner_in_shift_unit k i hc hc' o (s := 0) ⟨by norm_num,by norm_num⟩
  have h₁ := corner_in_shift_unit k i hc hc' o (s := 1) ⟨by norm_num,by norm_num⟩
  rw [shift_eq_chartAverage k i hw c o]
  unfold chartAverage
  simp only [sub_zero, show (1728:ℝ)-1 = 1727 by norm_num] at h₀ h₁
  exact closedSpline_mixFour_le M v hv ht ha h₀.1 h₀.2 h₁.1 h₁.2

theorem exists_X_cell {X : ℝ} (hx : X ∈ Icc 0 4608) :
    ∃ k : ℕ, k < 384 ∧ X-12*(k:ℝ) ∈ Icc 0 12 := by
  by_cases h : X=4608
  · subst X
    exact ⟨383,by decide,by norm_num [Set.mem_Icc]⟩
  let j := ⌊X/12⌋
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (div_nonneg hx.1 (by norm_num))
  have hcast : (j.toNat:ℝ) = (j:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
  have hlo : (j:ℝ) ≤ X/12 := Int.floor_le _
  have hhi : X/12 < (j:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨j.toNat, ?_, ?_⟩
  · have hj' : (j.toNat:ℝ) < 384 := by
      rw [hcast]
      have hlt := lt_of_le_of_ne hx.2 h
      linarith only [hlo,hlt]
    exact_mod_cast hj'
  · rw [hcast]
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩

private theorem corner_in_base_unit (k : ℕ) (i : Fin 6) {s : ℝ} (hs : s ∈ Icc 0 1) :
    cornerX k s i /48 ∈ unit ((k/4:ℕ):ℤ) := by
  have hv := stripLine_bounds hs i
  have h : k%4 + 4*(k/4) = k := Nat.mod_add_div k 4
  have hm : k%4 < 4 := Nat.mod_lt _ (by decide)
  have h' : ((k%4:ℕ):ℝ) + 4*((k/4:ℕ):ℝ) = k := by exact_mod_cast h
  have hm₁ : ((k%4:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show k%4 ≤ 3 by omega)
  have hm₀ : 0 ≤ ((k%4:ℕ):ℝ) := by positivity
  change ((k/4:ℕ):ℝ) ≤ (12*(k:ℝ)+stripLine s i)/48 ∧
    (12*(k:ℝ)+stripLine s i)/48 ≤ ((k/4:ℕ):ℝ)+1
  exact ⟨by linarith only [hv.1,h',hm₀],by linarith only [hv.2,h',hm₁]⟩

private theorem corner_base_cutoff {k : ℕ} (hk : k < 384) {s : ℝ}
    (hs : s ∈ Icc 0 1) (i : Fin 6) : |cornerX k s i/48| ≤ 96 := by
  have h := stripLine_bounds hs i
  have h' : (k:ℝ) ≤ 383 := by exact_mod_cast (show k ≤ 383 by omega)
  have hk₀ : 0 ≤ (k:ℝ) := by positivity
  apply abs_le.mpr
  change -(96:ℝ) ≤ (12*(k:ℝ)+stripLine s i)/48 ∧
    (12*(k:ℝ)+stripLine s i)/48 ≤ 96
  exact ⟨by linarith only [h.1,hk₀],by linarith only [h.2,h']⟩

theorem baseSpline_eq_average (v : ℤ → ℝ) {k : ℕ} (hk : k < 384)
    (i : Fin 5) {t a w : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1)
    (hw : w = mix a (stripLine t i.castSucc) (stripLine t i.succ)) :
    closedSpline 96 v ((12*(k:ℝ)+w)/48) =
      chartAverage k i t a (fun _ X => closedSpline 96 v (X/48)) := by
  have he : (12*(k:ℝ)+w)/48 = chartAverage k i t a (fun _ X => X/48) := by
    rw [hw,stripLine_mix t i.castSucc,stripLine_mix t i.succ]
    unfold chartAverage mixFour mix cornerX
    ring
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have ho : (1:ℝ) ∈ Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have h₀₀ := corner_in_base_unit k i.castSucc hz
  have h₀₁ := corner_in_base_unit k i.succ hz
  have h₁₀ := corner_in_base_unit k i.castSucc ho
  have h₁₁ := corner_in_base_unit k i.succ ho
  have h₁ : ((k/4:ℕ):ℤ)+1 ≤ 96 := by omega
  have h₂ : -(96:ℤ) ≤ ((k/4:ℕ):ℤ) := by omega
  rw [he]
  unfold chartAverage mixFour
  rw [closedSpline, ite_eq_left (unit_inside h₂ h₁ (mix_mem ht (mix_mem ha h₀₀ h₀₁) (mix_mem ha h₁₀ h₁₁))),
    knotSpline_mix v ht (mix_mem ha h₀₀ h₀₁) (mix_mem ha h₁₀ h₁₁),
    knotSpline_mix v ha h₀₀ h₀₁, knotSpline_mix v ha h₁₀ h₁₁]
  simp only [closedSpline,Int.cast_ofNat,
    ite_eq_left (corner_base_cutoff hk hz i.castSucc),ite_eq_left (corner_base_cutoff hk hz i.succ),
    ite_eq_left (corner_base_cutoff hk ho i.castSucc),ite_eq_left (corner_base_cutoff hk ho i.succ)]

def upperKnots (r : UpperRow) (j : ℤ) : ℝ := r.knot j.natAbs

def upperSpline (r : UpperRow) (X : ℝ) : ℝ := closedSpline 96 (upperKnots r) (X/48)

theorem upperKnots_nonneg (r : UpperRow) (j : ℤ) : 0 ≤ upperKnots r j := by
  unfold upperKnots
  positivity

theorem upperSpline_even (r : UpperRow) (X : ℝ) : upperSpline r (-X) = upperSpline r X := by
  unfold upperSpline closedSpline
  rw [neg_div, abs_neg, knotSpline_even _ (fun j => by simp [upperKnots])]

private theorem upperSpline_nat (r : UpperRow) (x : ℕ) :
    upperSpline r x = (r.value (x:ℤ):ℝ)/48 := by
  have hnon : 0 ≤ (x:ℝ)/48 := by positivity
  by_cases h : x ≤ 4608
  · have hcut : |(x:ℝ)/48| ≤ (96:ℝ) := by
      rw [abs_of_nonneg hnon]
      have h' : (x:ℝ) ≤ 4608 := by exact_mod_cast h
      linarith
    rw [upperSpline,closedSpline,ite_eq_left (by simpa using hcut)]
    by_cases hend : x=4608
    · subst x
      rw [show ((4608:ℕ):ℝ)/48 = (96:ℤ) by norm_num, knotSpline_int]
      norm_num [UpperRow.value,upperKnots]
    · let q := x/48
      let b := x%48
      have hq : q<96 := by dsimp [q]; omega
      have hb : b<48 := by dsimp [b]; exact Nat.mod_lt _ (by decide)
      have hb₀ : (0:ℝ) ≤ b := by positivity
      have hb₁ : (b:ℝ) ≤ 48 := by exact_mod_cast hb.le
      have hx : (b:ℝ)+48*(q:ℝ) = x := by
        exact_mod_cast (Nat.mod_add_div x 48)
      have hm : min 96 (q+1) = q+1 := min_eq_right (by omega)
      have harg : (x:ℝ)/48 ∈ unit ((q:ℕ):ℤ) := by
        simp only [unit,Set.mem_Icc,Int.cast_natCast]
        exact ⟨by linarith only [hx,hb₀],by linarith only [hx,hb₁]⟩
      rw [knotSpline_in_unit (upperKnots r) harg]
      have hsub : ((48-b:ℕ):ℝ) = 48-(b:ℝ) := Nat.cast_sub hb.le
      change mix ((x:ℝ)/48-((q:ℕ):ℤ)) (upperKnots r q) (upperKnots r ((q:ℤ)+1)) =
        (r.value (x:ℤ):ℝ)/48
      rw [show (q:ℤ)+1 = ((q+1:ℕ):ℤ) by norm_cast]
      rw [UpperRow.value]
      simp only [Int.natAbs_natCast,not_lt.mpr h,ite_false]
      change mix ((x:ℝ)/48-((q:ℕ):ℤ)) (upperKnots r q) (upperKnots r (q+1:ℕ)) =
        ((48-b)*r.knot q+b*r.knot (min 96 (q+1)):ℕ)/48
      rw [hm]
      have hIndex : (1+(q:ℤ)).natAbs = 1+q := by omega
      simp only [upperKnots,Int.natAbs_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,hsub]
      rw [show (x:ℝ)/48-(q:ℝ) = (b:ℝ)/48 by linarith only [hx]]
      unfold mix
      ring_nf
      rw [hIndex]
  · have hcut : ¬ |(x:ℝ)/48| ≤ (96:ℝ) := by
      rw [abs_of_nonneg hnon]
      have h' : (4608:ℝ) < x := by exact_mod_cast (lt_of_not_ge h)
      linarith
    have hcut' : ¬ |(x:ℝ)/48| ≤ ((96:ℤ):ℝ) := by simpa using hcut
    rw [upperSpline,closedSpline,ite_eq_right hcut']
    simp [UpperRow.value,lt_of_not_ge h]

theorem upperSpline_int (r : UpperRow) (x : ℤ) :
    upperSpline r x = (r.value x:ℝ)/48 := by
  have hcast : (x.natAbs:ℝ) = |(x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have he : upperSpline r |(x:ℝ)| = upperSpline r x := by
    rcases le_total (0:ℝ) x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,upperSpline_even]
  rw [← he,← hcast,upperSpline_nat]
  simp only [UpperRow.value,Int.natAbs_natCast]

def shiftSpline (r : UpperRow) (c o : ℤ) (U X : ℝ) : ℝ :=
  closedSpline 96 (upperKnots r) ((X+c*U+12*o)/12)

theorem shiftSpline_int (r : UpperRow) (c o U X : ℤ) :
    shiftSpline r c o U X = (r.value (4*(X+c*U+12*o)):ℝ)/48 := by
  rw [← upperSpline_int]
  unfold shiftSpline upperSpline
  push_cast
  congr 1
  ring

def realUpperNum (r : UpperRow) (U X : ℝ) : ℝ :=
  4 * (r.origin * shiftSpline r 0 0 U X +
    r.same * (shiftSpline r 0 288 U X + shiftSpline r 0 (-288) U X) +
    r.single * (shiftSpline r 1 0 U X + shiftSpline r (-1) 0 U X +
      shiftSpline r (-1) 288 U X + shiftSpline r 1 (-288) U X) +
    r.opposite * (shiftSpline r (-2) 288 U X + shiftSpline r 2 (-288) U X))

theorem realUpperNum_int (r : UpperRow) (U X : ℤ) :
    realUpperNum r U X = (r.transferNum X U:ℝ)/48 := by
  unfold realUpperNum
  simp only [shiftSpline_int,UpperRow.transferNum,UpperRow.shifted,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]
  have hp (a b : ℤ) (h : a=b) : (r.value (4*a):ℝ) = r.value (4*b) := by rw [h]
  rw [hp (X+0*U+12*0) X (by ring), hp (X+0*U+12*288) (X+3456) (by ring),
    hp (X+0*U+12*(-288)) (X-3456) (by ring),
    hp (X+1*U+12*0) (X+U) (by ring), hp (X+(-1)*U+12*0) (X-U) (by ring),
    hp (X+(-1)*U+12*288) (X+(3456-U)) (by ring),
    hp (X+1*U+12*(-288)) (X-(3456-U)) (by ring),
    hp (X+(-2)*U+12*288) (X+(3456-2*U)) (by ring),
    hp (X+2*U+12*(-288)) (X-(3456-2*U)) (by ring)]
  ring

private def cornerIndex (k : ℕ) (e : Fin 2) (i : Fin 6) : ℕ :=
  12*k + match i.val with
    | 0 => 0
    | 1 => e.val
    | 2 => 2*e.val
    | 3 => 12-2*e.val
    | 4 => 12-e.val
    | _ => 12

theorem cornerX_index (k : ℕ) (e : Fin 2) (i : Fin 6) :
    cornerX k e.val i = cornerIndex k e i := by
  fin_cases e <;> fin_cases i <;> norm_num [cornerIndex,cornerX,stripLine]

private theorem cornerVertex_period (x u k : ℤ) :
    wallVertex (12*k+x) u = wallVertex x u := by
  have h (v : ℤ) : (12*k+v)%12 = v%12 := by omega
  unfold wallVertex
  rw [h x, show 12*k+x-u=12*k+(x-u) by ring, h (x-u),
    show 12*k+x+u=12*k+(x+u) by ring, h (x+u),
    show 12*k+x-2*u=12*k+(x-2*u) by ring, h (x-2*u),
    show 12*k+x+2*u=12*k+(x+2*u) by ring, h (x+2*u)]

private theorem vertex_cornerIndex (k : ℕ) (e : Fin 2) (i : Fin 6) :
    wallVertex (cornerIndex k e i) (1728-(e.val:ℤ)) = true := by
  unfold cornerIndex
  push_cast
  rw [cornerVertex_period]
  fin_cases e <;> fin_cases i <;> decide

theorem realCorner (r : UpperRow) (hr : wallCheck r) {k : ℕ} (hk : k<384)
    (e : Fin 2) (i : Fin 6) :
    (r.denominator:ℝ)*realUpperNum r (1728-e.val) (cornerX k e.val i) ≤
      (r.numerator:ℝ)*upperSpline r (cornerX k e.val i) := by
  let x := cornerIndex k e i
  have ex : cornerX k e.val i = (x:ℝ) := cornerX_index k e i
  have hk' : (k:ℝ) ≤ 383 := by exact_mod_cast (show k≤383 by omega)
  have he : (e.val:ℝ) ∈ Icc 0 1 := by fin_cases e <;> norm_num [Set.mem_Icc]
  have hb := (stripLine_bounds he i).2
  have hx : x ≤ 4608 := by
    have hcast : (x:ℝ) ≤ 4608 := by
      rw [← ex]
      unfold cornerX
      linarith only [hk',hb]
    exact_mod_cast hcast
  have hv := vertex_cornerIndex k e i
  rw [ex]
  have hU : (1728:ℝ)-(e.val:ℝ) = ((1728-(e.val:ℤ):ℤ):ℝ) := by push_cast; rfl
  rw [hU, ← Int.cast_natCast x, realUpperNum_int,upperSpline_int]
  have hcheck : r.denominator*r.transferNum x (1728-(e.val:ℤ)) ≤ r.numerator*r.value x := by
    have h := hr x hx
    fin_cases e
    · exact h.2 (by simpa [x] using hv)
    · exact h.1 (by simpa [x] using hv)
  have hreal : (r.denominator:ℝ)*r.transferNum x (1728-(e.val:ℤ)) ≤ r.numerator*r.value x := by
    exact_mod_cast hcheck
  linarith only [hreal]

private theorem realUpperNum_le_average (r : UpperRow) (k : ℕ) (i : Fin 5)
    {t a w : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1)
    (hw : w = mix a (stripLine t i.castSucc) (stripLine t i.succ)) :
    realUpperNum r (1728-t) (12*k+w) ≤ chartAverage k i t a (realUpperNum r) := by
  have step (c o : ℤ) (hc : -2 ≤ c) (hc' : c ≤ 2) :
      shiftSpline r c o (1728-t) (12*k+w) ≤ chartAverage k i t a (shiftSpline r c o) :=
    shiftedSpline_le_average 96 (upperKnots r) (upperKnots_nonneg r) k i ht ha hw hc hc' o
  unfold realUpperNum
  simp only [chartAverage_mul,chartAverage_add]
  gcongr <;> apply step <;> decide

/-- The sparse production wall checks imply the full inequality on the
real spatial and parameter rectangle. All spatial endpoint values are included. -/
theorem realUpper_of_wall (r : UpperRow) (hr : wallCheck r) {U X : ℝ}
    (hU : U ∈ Icc 1727 1728) (hX : X ∈ Icc 0 4608) :
    (r.denominator:ℝ)*realUpperNum r U X ≤ (r.numerator:ℝ)*upperSpline r X := by
  obtain ⟨k,hk,hXk⟩ := exists_X_cell hX
  let t := 1728-U
  let w := X-12*(k:ℝ)
  have ht : t ∈ Icc 0 1 := ⟨by dsimp [t]; linarith only [hU.2],by dsimp [t]; linarith only [hU.1]⟩
  obtain ⟨i,a,ha,hw⟩ := stripChart ht hXk
  have hm : realUpperNum r U X ≤ chartAverage k i t a (realUpperNum r) := by
    have h := realUpperNum_le_average r k i ht ha hw
    rw [show (1728:ℝ)-t=U by dsimp [t]; ring, show 12*(k:ℝ)+w=X by dsimp [w]; ring] at h
    exact h
  have hb : upperSpline r X = chartAverage k i t a (fun _ X => upperSpline r X) := by
    have hb' := baseSpline_eq_average (upperKnots r) hk i ht ha (w := w) hw
    rw [show 12*(k:ℝ)+w=X by dsimp [w]; ring] at hb'
    exact hb'
  calc
    (r.denominator:ℝ)*realUpperNum r U X ≤ (r.denominator:ℝ)*chartAverage k i t a (realUpperNum r) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = chartAverage k i t a (fun U X => (r.denominator:ℝ)*realUpperNum r U X) :=
      (chartAverage_mul ..).symm
    _ ≤ chartAverage k i t a (fun _ X => (r.numerator:ℝ)*upperSpline r X) := by
      apply chartAverage_mono k i ht ha
      · simpa using realCorner r hr hk (0:Fin 2) i.castSucc
      · simpa using realCorner r hr hk (0:Fin 2) i.succ
      · simpa [show (1728:ℝ)-1=1727 by norm_num] using realCorner r hr hk (1:Fin 2) i.castSucc
      · simpa [show (1728:ℝ)-1=1727 by norm_num] using realCorner r hr hk (1:Fin 2) i.succ
    _ = (r.numerator:ℝ)*upperSpline r X := by rw [chartAverage_mul,← hb]

end

end Favard.BalancedRows

#print axioms Favard.BalancedRows.shiftedSpline_le_average
#print axioms Favard.BalancedRows.upperSpline_int
#print axioms Favard.BalancedRows.realUpper_of_wall
