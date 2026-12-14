import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Geometry for a shared parameter in the positive dual denominator.
The horizontal coordinate is X and the vertical coordinate is twice U. -/
noncomputable section
open Set Finset

namespace Favard.DualCorrelated

/-- A genuine knot line has its offset on the 12-lattice. A horizontal
parameter boundary may have any even integer offset. -/
structure Cut where
  slope : ℤ
  offset : ℤ
  bounded_slope : slope ∈ Set.Icc (-2) 2
  even_offset : (2:ℤ) ∣ offset
  knot_offset : slope ≠ 0 → (12:ℤ) ∣ offset

def Cut.atReal (l : Cut) (x : ℝ) : ℝ := (l.slope:ℝ)*x+l.offset
def Cut.atInt (l : Cut) (x : ℤ) : ℤ := l.slope*x+l.offset

theorem Cut.cast_atInt (l : Cut) (x : ℤ) : (l.atInt x:ℝ) = l.atReal x := by
  simp [Cut.atInt,Cut.atReal]

theorem Cut.crossing_integer (l r : Cut) (h : l.slope ≠ r.slope) :
    ∃ k : ℤ, (l.slope-r.slope)*k=r.offset-l.offset := by
  have h₂ : (2:ℤ) ∣ r.offset-l.offset := dvd_sub r.even_offset l.even_offset
  have hlo := l.bounded_slope.1
  have hhi := l.bounded_slope.2
  have hro := r.bounded_slope.1
  have hri := r.bounded_slope.2
  have hd : (l.slope-r.slope) ∣ r.offset-l.offset := by
    by_cases hl : l.slope=0
    · apply dvd_trans _ h₂
      rw [hl,zero_sub]
      interval_cases r.slope <;> first | contradiction | decide
    · by_cases hr : r.slope=0
      · apply dvd_trans _ h₂
        rw [hr,sub_zero]
        interval_cases l.slope <;> first | contradiction | decide
      · apply dvd_trans _ (dvd_sub (r.knot_offset hr) (l.knot_offset hl))
        interval_cases l.slope <;> interval_cases r.slope <;> first | contradiction | decide
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,hk.symm⟩

/-- Ordered cuts at an interior point remain ordered to both integer
edges of its strip. -/
theorem Cut.order_on_strip (l r : Cut) (e : ℤ) {x y : ℝ}
    (hx : x ∈ Ioo (e:ℝ) ((e:ℝ)+1)) (hy : y ∈ Icc (e:ℝ) ((e:ℝ)+1))
    (h : l.atReal x ≤ r.atReal x) : l.atReal y ≤ r.atReal y := by
  by_cases hs : l.slope=r.slope
  · simp only [Cut.atReal,hs] at h ⊢
    linarith only [h]
  obtain ⟨k,hk⟩ := l.crossing_integer r hs
  have hk' : ((l.slope:ℝ)-r.slope)*(k:ℝ)=(r.offset:ℝ)-l.offset := by exact_mod_cast hk
  have heq (z : ℝ) : l.atReal z-r.atReal z=((l.slope:ℝ)-r.slope)*(z-k) := by
    unfold Cut.atReal
    linear_combination hk'
  have hz : ((l.slope:ℝ)-r.slope)*(x-k) ≤ 0 := heq x ▸ sub_nonpos.mpr h
  apply sub_nonpos.mp
  rw [heq]
  rcases lt_or_gt_of_ne hs with hneg|hpos
  · have hs' : (l.slope:ℝ)-r.slope < 0 := sub_neg.mpr (by exact_mod_cast hneg)
    have hxk : (k:ℝ) ≤ x := sub_nonneg.mp (nonneg_of_mul_nonpos_right hz hs')
    have hk_e : k ≤ e := by
      have hxk' := hxk.trans_lt hx.2
      have he' : (k:ℝ) < ((e+1:ℤ):ℝ) := by simpa only [Int.cast_add,Int.cast_one] using hxk'
      have : k<e+1 := by exact_mod_cast he'
      omega
    exact mul_nonpos_of_nonpos_of_nonneg hs'.le (sub_nonneg.mpr ((by exact_mod_cast hk_e : (k:ℝ) ≤ e).trans hy.1))
  · have hs' : 0 < (l.slope:ℝ)-r.slope := sub_pos.mpr (by exact_mod_cast hpos)
    have hxk : x ≤ (k:ℝ) := sub_nonpos.mp (nonpos_of_mul_nonpos_right hz hs')
    have he_k : e+1 ≤ k := by
      have : e<k := by exact_mod_cast hx.1.trans_le hxk
      omega
    have he' : (e:ℝ)+1 ≤ k := by exact_mod_cast he_k
    exact mul_nonpos_of_nonneg_of_nonpos hs'.le (sub_nonpos.mpr (hy.2.trans he'))

set_option maxHeartbeats 450000 in
/-- A lower interpolation bound for a function affine in a cell cut out by
integer-aligned lines. Exact checks at the two ends of the unit strip need
only integer values of the doubled parameter. -/
theorem strip_affine_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (lower upper : ι → Cut) (F : ℝ → ℝ → ℝ) (e : ℤ) {x y c₀ c₁ α β χ : ℝ}
    (hx : x ∈ Ioo (e:ℝ) ((e:ℝ)+1))
    (hy : ∀ i, (lower i).atReal x ≤ y ∧ y ≤ (upper i).atReal x)
    (haffine : ∀ X Y : ℝ, X ∈ Icc (e:ℝ) ((e:ℝ)+1) →
      (∀ i, (lower i).atReal X ≤ Y ∧ Y ≤ (upper i).atReal X) → F X Y=α*X+β*Y+χ)
    (h₀ : ∀ Y : ℤ, (∀ i, (lower i).atInt e ≤ Y ∧ Y ≤ (upper i).atInt e) → c₀ ≤ F e Y)
    (h₁ : ∀ Y : ℤ, (∀ i, (lower i).atInt (e+1) ≤ Y ∧ Y ≤ (upper i).atInt (e+1)) → c₁ ≤ F ((e+1:ℤ):ℝ) Y) :
    (1-(x-e))*c₀+(x-e)*c₁ ≤ F x y := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (lower i).atReal x)
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => (upper j).atReal x)
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  let l := lower i
  let r := upper j
  have hl (k : ι) (X : ℝ) (hX : X ∈ Icc (e:ℝ) ((e:ℝ)+1)) : (lower k).atReal X ≤ l.atReal X :=
    (lower k).order_on_strip l e hx hX (hi k (Finset.mem_univ _))
  have hu (k : ι) (X : ℝ) (hX : X ∈ Icc (e:ℝ) ((e:ℝ)+1)) : r.atReal X ≤ (upper k).atReal X :=
    r.order_on_strip (upper k) e hx hX (hj k (Finset.mem_univ _))
  have hlr (X : ℝ) (hX : X ∈ Icc (e:ℝ) ((e:ℝ)+1)) : l.atReal X ≤ r.atReal X :=
    l.order_on_strip r e hx hX ((hy i).1.trans (hy j).2)
  have hL (e' : ℤ) (h' : (e':ℝ) ∈ Icc (e:ℝ) ((e:ℝ)+1)) (i' : ι) :
      (lower i').atInt e' ≤ l.atInt e' ∧ l.atInt e' ≤ (upper i').atInt e' := by
    have ha := hl i' _ h'
    have hb := (hlr _ h').trans (hu i' _ h')
    rw [← Cut.cast_atInt,← Cut.cast_atInt] at ha hb
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have hU (e' : ℤ) (h' : (e':ℝ) ∈ Icc (e:ℝ) ((e:ℝ)+1)) (i' : ι) :
      (lower i').atInt e' ≤ r.atInt e' ∧ r.atInt e' ≤ (upper i').atInt e' := by
    have ha := (hl i' _ h').trans (hlr _ h')
    have hb := hu i' _ h'
    rw [← Cut.cast_atInt,← Cut.cast_atInt] at ha hb
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have he₀ : (e:ℝ) ∈ Icc (e:ℝ) ((e:ℝ)+1) := ⟨le_rfl,by linarith⟩
  have he₁ : ((e+1:ℤ):ℝ) ∈ Icc (e:ℝ) ((e:ℝ)+1) := by push_cast; exact ⟨by linarith,le_rfl⟩
  have h₀l := h₀ (l.atInt e) (hL e he₀)
  have h₀r := h₀ (r.atInt e) (hU e he₀)
  have h₁l := h₁ (l.atInt (e+1)) (hL (e+1) he₁)
  have h₁r := h₁ (r.atInt (e+1)) (hU (e+1) he₁)
  have hFInt (e' : ℤ) (Y : ℤ) (hX : (e':ℝ) ∈ Icc (e:ℝ) ((e:ℝ)+1))
      (hY : ∀ k, (lower k).atInt e' ≤ Y ∧ Y ≤ (upper k).atInt e') :
      F e' Y=α*e'+β*Y+χ := haffine _ _ hX (fun k => by
        obtain ⟨ha,hb⟩ := hY k
        rw [← Cut.cast_atInt,← Cut.cast_atInt]
        exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
  rw [hFInt _ _ he₀ (hL e he₀),Cut.cast_atInt] at h₀l
  rw [hFInt _ _ he₀ (hU e he₀),Cut.cast_atInt] at h₀r
  rw [hFInt _ _ he₁ (hL (e+1) he₁),Cut.cast_atInt,Int.cast_add,Int.cast_one] at h₁l
  rw [hFInt _ _ he₁ (hU (e+1) he₁),Cut.cast_atInt,Int.cast_add,Int.cast_one] at h₁r
  let t := x-e
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by dsimp [t]; linarith [hx.1],by dsimp [t]; linarith [hx.2]⟩
  have hmix (g : Cut) : (1-t)*(α*e+β*g.atReal e+χ)+t*(α*((e:ℝ)+1)+β*g.atReal ((e:ℝ)+1)+χ) =
      α*x+β*g.atReal x+χ := by dsimp [t,Cut.atReal]; ring
  have hlow : (1-t)*c₀+t*c₁ ≤ α*x+β*l.atReal x+χ := by
    rw [← hmix l]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀l (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left h₁l ht.1)
  have hupp : (1-t)*c₀+t*c₁ ≤ α*x+β*r.atReal x+χ := by
    rw [← hmix r]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀r (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left h₁r ht.1)
  change (1-t)*c₀+t*c₁ ≤ _
  rw [haffine x y ⟨hx.1.le,hx.2.le⟩ hy]
  rcases le_total 0 β with hβ|hβ
  · exact hlow.trans (by linarith only [mul_le_mul_of_nonneg_left (hy i).1 hβ])
  · exact hupp.trans (by linarith only [mul_le_mul_of_nonpos_left (hy j).2 hβ])

end Favard.DualCorrelated
