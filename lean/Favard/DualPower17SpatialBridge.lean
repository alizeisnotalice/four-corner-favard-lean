import Favard.DualPower17PacketSound
import Favard.DualPower17Terms
import Favard.DualSpatialReal
import Favard.DualRowsSound

/-! Convert signed integer tangent bounds into the continuous real dual inequality. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualPower17

open DualRows

private theorem sum16_cast (f : Digit → ℕ) : (sum16 f:ℝ) = ∑ d, (f d:ℝ) := by
  simp [sum16,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem ratio_bound_of_signed_checks {r : Template} {u x : ℝ}
    (hR : 0 < r.R) (hu : 1 ≤ u ∧ u ≤ 3/2)
    (hg : DualSpatial.Comparable (profile r))
    (hshift : ∀ d : Digit, (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ))
    (hedge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) → ratioOK r e = true)
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    let e := ⌊4*(r.R:ℝ)*x⌋
    (profile r x)/(DualSpatial.L u (profile r) x) ≤ (ratio r e:ℝ)/unit := by
  let e := ⌊4*(r.R:ℝ)*x⌋
  let t := 4*(r.R:ℝ)*x-e
  let w := fun k : ℤ => (knot r k:ℝ)
  have hR' : 0 < (r.R:ℝ) := by exact_mod_cast hR
  have he₀ : (e:ℝ) ≤ 4*(r.R:ℝ)*x := Int.floor_le _
  have he₁ : 4*(r.R:ℝ)*x < (e:ℝ)+1 := Int.lt_floor_add_one _
  have ht : t ∈ Ico 0 1 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have h₁ : -4*(r.R:ℤ) ≤ e := by
    apply Int.le_floor.mpr; push_cast; nlinarith only [mul_pos hR' (sub_pos.mpr hx.1)]
  have h₂ : e < 4*(r.R:ℤ) := by
    apply Int.floor_lt.mpr; push_cast; nlinarith only [mul_pos hR' (sub_pos.mpr hx.2)]
  have he := of_decide_eq_true (hedge e h₁ h₂)
  let v := (ratio r e:ℝ)
  have hleft : (unit:ℝ)*(numerator r e:ℝ) ≤ v*(sum16 (lower r e):ℝ) := by dsimp [v]; exact_mod_cast he.1
  have hright : (unit:ℝ)*(numerator r (e+1):ℝ) ≤ v*(sum16 (lower r (e+1)):ℝ) := by dsimp [v]; exact_mod_cast he.2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hden (d : Digit) : (1-t)*(lower r e d:ℝ)+t*(lower r (e+1) d:ℝ) ≤
      profile r (4*x+DualSpatial.shift u d) := by
    apply le_trans (slide_lower w e (lo r d) (hi r d) ht (hshift d)
      (fun j hj hj' => by dsimp [w]; exact_mod_cast lower_le r e j d hj hj')
      (fun j hj hj' => by dsimp [w]; exact_mod_cast lower_le r (e+1) j d hj hj')) (le_of_eq ?_)
    congr 1
    dsimp [t]; ring
  have hp : (unit:ℝ)*(4*profile r x) ≤ v * ∑ d : Digit, profile r (4*x+DualSpatial.shift u d) := by
    have hn := knotSpline_refine w (D := 4) (by decide) e (t := t) ⟨ht.1,ht.2.le⟩
    norm_num only [Int.cast_ofNat] at hn
    have hn' : 4*profile r x = (1-t)*(numerator r e:ℝ)+t*(numerator r (e+1):ℝ) := by
      rw [numerator_correct,numerator_correct]
      push_cast
      unfold profile
      change 4*knotSpline w _ = _
      rw [show (r.R:ℝ)*x = ((e:ℝ)+t)/4 by dsimp [t]; ring, hn]
      dsimp [w]; ring
    rw [hn']
    have hd := Finset.sum_le_sum (fun d (_ : d ∈ (Finset.univ : Finset Digit)) => hden d)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← sum16_cast] at hd
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hleft),
      mul_nonneg ht.1 (sub_nonneg.mpr hright), mul_nonneg hv (sub_nonneg.mpr hd)]
  have hpos : 0 < DualSpatial.L u (profile r) x :=
    (hg.next hu.1 hu.2).pos (lt_of_lt_of_le (sub_pos.mpr (abs_lt.mpr hx)) (le_max_left _ _))
  apply (div_le_div_iff₀ hpos (by norm_num [unit] : (0:ℝ)<unit)).mpr
  rw [DualSpatial.L_eq_sum]
  change _ ≤ v * _
  linarith only [hp]


theorem realRow_of_signed_integer_checks {r : Template} {u : ℝ} {bound low high : ℕ}
    (hR : 0 < r.R) (hu : 1 ≤ u ∧ u ≤ 3/2)
    (hshift : ∀ d : Digit, (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ))
    (hratio : ∀ x ∈ Ioo (-1:ℝ) 1,
      0 ≤ profile r x / DualSpatial.L u (profile r) x ∧
      profile r x / DualSpatial.L u (profile r) x ≤
        (ratio r ⌊4*(r.R:ℝ)*x⌋ : ℝ)/unit)
    (hedge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) →
      tangentNumerator unit (ratio r e)*cellWeight r (e/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℤ, -(r.R:ℤ) ≤ i → i < (r.R:ℤ) →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i) :
    DualSpatialReal.Row (17/8) u ((bound:ℝ)/100000) (DualRows.weight r) (profile r) := by
  apply DualSpatialReal.seventeenEighthRow_of_pointwise
  intro y hy
  let i := ⌊(r.R:ℝ)*y⌋
  have hR' : 0 < (r.R:ℝ) := by exact_mod_cast hR
  have hdigit (k : Fin 4) : transferDigit u k ∈ Icc (0:ℝ) 3 := by
    fin_cases k
    · change 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 3; norm_num
    · change 0 ≤ u ∧ u ≤ 3; constructor <;> linarith [hu.1,hu.2]
    · change 0 ≤ 3-u ∧ 3-u ≤ 3; constructor <;> linarith [hu.1,hu.2]
    · change 0 ≤ (3:ℝ) ∧ (3:ℝ) ≤ 3; norm_num
  have hi₁ : -(r.R:ℤ) ≤ i := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith only [mul_pos hR' (sub_pos.mpr hy.1)]
  have hi₂ : i < (r.R:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith only [mul_pos hR' (sub_pos.mpr hy.2)]
  have hm₁ : (i:ℝ) ≤ r.R*y := Int.floor_le _
  have hm₂ : r.R*y < (i:ℝ)+1 := Int.lt_floor_add_one _
  let maxes := fun d : Digit => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat
  have hterm (d : Digit) :
      let x := (y-DualSpatial.shift u d)/4
      DualRows.weight r x*(profile r x / DualSpatial.L u (profile r) x)^(25/8:ℝ) ≤ (maxes d:ℝ)/unit := by
    let x := (y-DualSpatial.shift u d)/4
    let e := ⌊4*(r.R:ℝ)*x⌋
    have hx : x ∈ Ioo (-1:ℝ) 1 := by
      dsimp [x,DualSpatial.shift]
      constructor <;> linarith [(hdigit d.1).1,(hdigit d.1).2,(hdigit d.2).1,(hdigit d.2).2,hy.1,hy.2]
    have h₁ : -4*(r.R:ℤ) ≤ e := by
      apply Int.le_floor.mpr
      push_cast
      nlinarith only [mul_pos hR' (sub_pos.mpr hx.1)]
    have h₂ : e < 4*(r.R:ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      nlinarith only [mul_pos hR' (sub_pos.mpr hx.2)]
    have he' : 4*(r.R:ℝ)*x = (r.R:ℝ)*y-(r.R:ℝ)*DualSpatial.shift u d := by dsimp [x]; ring
    have he₀ : i-hi r d ≤ e := by
      apply Int.le_floor.mpr
      rw [he']
      push_cast
      linarith [(hshift d).2]
    have he₁ : e ≤ i-lo r d := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr
      rw [he']
      push_cast
      linarith [(hshift d).1]
    have hw : DualRows.weight r x = (cellWeight r (e/4):ℝ) := by
      dsimp [DualRows.weight,e]
      congr 2
      have hh := Int.floor_div_natCast (4*(r.R:ℝ)*x) 4
      norm_num only [Nat.cast_ofNat] at hh
      rw [← hh]
      congr 1
      ring
    have hv : coefficientLimb low high e ≤ maxes d := by
      have hm : (e-(i-hi r d)).toNat ≤ (hi r d-lo r d).toNat := by omega
      have h := DualRows.le_maxAt (coefficientLimb low high) (i-hi r d) hm
      simpa only [maxes, show i-hi r d+((e-(i-hi r d)).toNat:ℤ)=e by omega] using h
    change DualRows.weight r x*(profile r x / DualSpatial.L u (profile r) x)^(25/8:ℝ) ≤ _
    rw [hw]
    exact (weighted_pow25_8_le_tangent (by decide : 0 < unit) (hratio x hx).1
      (hratio x hx).2 (hedge e h₁ h₂)).trans (by gcongr)
  have hnat : (∑ d, maxes d) ≤ 160*bound*cellWeight r i := by
    have hcast : ((∑ d, maxes d : ℕ):ℝ) ≤ ((160*bound*cellWeight r i:ℕ):ℝ) := by
      rw [Nat.cast_sum, ← sum16_cast]
      exact_mod_cast hcell i hi₁ hi₂
    exact_mod_cast hcast
  exact bounding_dual_sum _ _ hterm hnat

theorem realRow_of_signed_packets {r : Template} {u : ℝ} {bound low high : ℕ}
    (hR : 0 < r.R) (hu : 1 ≤ u ∧ u ≤ 3/2)
    (hg : DualSpatial.Comparable (profile r))
    (hshift : ∀ d : Digit, (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ))
    (hratio : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) → ratioOK r e = true)
    (hedge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) →
      tangentNumerator unit (ratio r e)*cellWeight r (e/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℤ, -(r.R:ℤ) ≤ i → i < (r.R:ℤ) →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i) :
    DualSpatialReal.Row (17/8) u ((bound:ℝ)/100000) (DualRows.weight r) (profile r) := by
  apply realRow_of_signed_integer_checks hR hu hshift _ hedge hcell
  intro x hx
  exact ⟨div_nonneg (hg.nonneg x) ((hg.next hu.1 hu.2).nonneg x),
    ratio_bound_of_signed_checks hR hu hg hshift hratio hx⟩

#print axioms realRow_of_signed_packets
end Favard.DualPower17
