import Favard.DualPower17Reflection

/-! Row metadata and compact-interior inverse moments for checked shifted splines. -/
noncomputable section
open MeasureTheory Set
namespace Favard.DualPower17
open DualRows

structure TangentGeometry (r : Template) : Prop where
  size : 0 < r.R
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  posKnot : ∀ {k : ℕ}, k < r.R → 0 < knot r k ∧ 0 < cellWeight r k

theorem comparable_of_geometry {r : Template} (hc : TangentGeometry r) : DualSpatial.Comparable (profile r) := by
  let R := (r.R:ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hc.size
  let U := 1 + ∑ i : Fin r.R, (knot r i.val : ℝ)
  have hU : 0 < U := by dsimp [U]; positivity
  have hkn (k : ℤ) : (knot r k:ℝ) =
      if k.natAbs < r.R then ((knot r k.natAbs:ℕ):ℝ) else 0 := by
    by_cases h : k.natAbs < r.R
    · simp only [h, ↓reduceIte]; unfold knot; rfl
    · simp [knot,h,le_of_not_gt h]
  have he : profile r = splineProfile r.R (fun k => (knot r k:ℝ)) := by
    funext x
    simp only [profile, splineProfile, funext hkn]
  refine ⟨(show Continuous (profile r) by unfold profile; fun_prop).measurable,
    1, U*R, by norm_num, mul_pos hU hR, ?_⟩
  rw [he]
  apply splineProfile_tent_bounds hc.size
  intro k hk
  have h₀ : (1:ℝ) ≤ (knot r k:ℝ) := by exact_mod_cast (hc.posKnot hk).1
  have h₁ : (knot r k:ℝ) ≤ U := by
    have hh := Finset.single_le_sum (f := fun i : Fin r.R => (knot r i.val:ℝ))
      (fun i (_ : i ∈ Finset.univ) => by positivity) (Finset.mem_univ (⟨k,hk⟩ : Fin r.R))
    dsimp [U]; dsimp at hh; linarith
  have h₂ : (k:ℝ)+1 ≤ R := by dsimp [R]; exact_mod_cast hk
  have h₃ : (0:ℝ) ≤ k := by positivity
  constructor
  · change 1*(1-(k:ℝ)/R) ≤ _
    linarith [div_nonneg h₃ hR.le]
  · change _ ≤ U*R*(1-(k:ℝ)/R)
    rw [show U*R*(1-(k:ℝ)/R) = U*(R-k) by field_simp]
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hU.le]

theorem weight_bounds_of_geometry {r : Template} (hc : TangentGeometry r) (x : ℝ) :
    1 ≤ DualRows.weight r x ∧ DualRows.weight r x ≤ 4294967296 := by
  let k := edgeAbs ⌊r.R*x⌋
  by_cases h : k < r.R
  · have h' := (hc.posKnot h).2
    have hk : edgeAbs (k:ℤ) = k := by simp [edgeAbs]
    simp only [cellWeight,hk,h,↓reduceIte] at h'
    have he : DualRows.weight r x = (limb r.weights k:ℝ) := by
      change ((if k < r.R then _ else 1 : ℕ):ℝ) = _
      simp only [h,↓reduceIte]; rfl
    have hlt := Nat.mod_lt (r.weights >>> (32*k)) (by decide : 0 < 4294967296)
    change _ < _ at hlt
    rw [he]
    constructor
    · exact_mod_cast h'
    · exact_mod_cast hlt.le
  · have he : DualRows.weight r x = 1 := by change ((if k < r.R then _ else 1 : ℕ):ℝ) = _; simp [h]
    rw [he]; norm_num

theorem weight_ok_of_geometry {r : Template} (hc : TangentGeometry r) : DualSpatial.Weight (DualRows.weight r) := by
  have hm : Measurable (fun k : ℤ => ((cellWeight r k:ℕ):ℝ)) := measurable_of_countable _
  exact ⟨hm.comp (Int.measurable_floor.comp (by fun_prop)), fun x => by linarith [(weight_bounds_of_geometry hc x).1],
    4294967296, fun x => (weight_bounds_of_geometry hc x).2⟩

theorem shift_mem_of_geometry {r : Template} (hc : TangentGeometry r) {u : ℝ}
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (d : Digit) :
    (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ) := by
  let t := ((r.R:ℝ)*u-r.A)/((r.B:ℝ)-r.A)
  have hd : 0 < (r.B:ℝ)-r.A := sub_pos.mpr (by exact_mod_cast hc.range.2.1)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hU.1) hd.le,
    (div_le_one hd).mpr (by linarith [hU.2])⟩
  have ht' : t * ((r.B:ℝ)-r.A) = (r.R:ℝ)*u-r.A := div_mul_cancel₀ _ hd.ne'
  have hlabel (i : Fin 4) : r.R * transferDigit u i =
      (1-t)*(digit r r.A i:ℝ) + t*(digit r r.B i:ℝ) := by
    fin_cases i
    · change r.R*0 = (1-t)*(0:ℝ)+t*0; ring
    · change r.R*u = (1-t)*(r.A:ℝ)+t*r.B; linarith only [ht']
    · change r.R*(3-u) = (1-t)*((3*(r.R:ℤ)-r.A:ℤ):ℝ)+t*((3*(r.R:ℤ)-r.B:ℤ):ℝ)
      push_cast; linarith only [ht']
    · change r.R*3 = (1-t)*((3*(r.R:ℤ):ℤ):ℝ)+t*((3*(r.R:ℤ):ℤ):ℝ)
      push_cast; ring
  have he : r.R*DualSpatial.shift u d =
      (1-t)*(delta r r.A d:ℝ) + t*(delta r r.B d:ℝ) := by
    simp only [DualSpatial.shift,delta,Int.cast_sub,mul_sub,hlabel]; ring
  rw [he]
  have hmin (X Y : ℝ) (a b : ℝ) (hx : X ≤ a) (hy : X ≤ b) : X ≤ (1-t)*a+t*b := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx),
      mul_nonneg ht.1 (sub_nonneg.mpr hy)]
  have hmax (X a b : ℝ) (hx : a ≤ X) (hy : b ≤ X) : (1-t)*a+t*b ≤ X := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx),
      mul_nonneg ht.1 (sub_nonneg.mpr hy)]
  constructor
  · apply hmin _ 0 <;> exact_mod_cast (by first | apply min_le_left | apply min_le_right)
  · apply hmax <;> exact_mod_cast (by first | apply le_max_left | apply le_max_right)

theorem row_of_finite_checks {r : Template} {u : ℝ} {bound low high : ℕ}
    (hc : TangentGeometry r)
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ))
    (hratio : ∀ e : ℕ, e < 4*r.R → ratioOK r e = true)
    (hedge : ∀ e : ℕ, e < 4*r.R →
      tangentNumerator unit (ratio r e)*cellWeight r ((e:ℤ)/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℕ, i < r.R →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i) :
    1 ≤ u ∧ u ≤ 3/2 ∧
      DualSpatialReal.Row (17/8) u ((bound:ℝ)/100000) (DualRows.weight r) (profile r) := by
  have hR : 0 < (r.R:ℝ) := by exact_mod_cast hc.size
  have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hc.range.1
  have hB : 2*((r.B:ℝ)) ≤ 3*((r.R:ℝ)) := by exact_mod_cast hc.range.2.2
  have h₁ : 1 ≤ u := by
    by_contra! hh
    nlinarith only [hA,hU.1,mul_pos hR (sub_pos.mpr hh)]
  have h₂ : u ≤ 3/2 := by
    by_contra! hh
    nlinarith only [hB,hU.2,mul_pos hR (sub_pos.mpr hh)]
  exact ⟨h₁,h₂,realRow_of_nonnegative_packets hc.size ⟨h₁,h₂⟩
    (comparable_of_geometry hc) (shift_mem_of_geometry hc hU) hratio hedge hcell⟩

theorem inverseMoment_of_finite_checks {r : Template} {bound low high : ℕ}
    (hc : TangentGeometry r)
    (hratio : ∀ e : ℕ, e < 4*r.R → ratioOK r e = true)
    (hedge : ∀ e : ℕ, e < 4*r.R →
      tangentNumerator unit (ratio r e)*cellWeight r ((e:ℤ)/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℕ, i < r.R →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ {z : ℝ | (r.R:ℝ)*(3*z) ∈ Icc (r.A:ℝ) (r.B:ℝ)}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ C*((bound:ℝ)/100000)^b := by
  refine DualSpatialReal.inverseSeventeenEighthFamily (ι := Unit) _ _ (by positivity)
    (fun _ => DualRows.weight r) (fun _ => profile r)
    (fun _ => weight_ok_of_geometry hc) (fun _ => comparable_of_geometry hc) ?_ hε hε' ?_
  · intro z hz
    obtain ⟨h₁,h₂,hr⟩ := row_of_finite_checks hc (u := 3*z) hz hratio hedge hcell
    exact ⟨h₁,h₂,(),hr⟩
  · exact fun _ => ⟨1,by norm_num,fun x _ => (weight_bounds_of_geometry hc x).1⟩

#print axioms inverseMoment_of_finite_checks
end Favard.DualPower17
