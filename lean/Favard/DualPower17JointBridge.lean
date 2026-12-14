import Favard.CorrelatedDualRow
import Favard.DualPower17ScalarPacket
import Favard.CorrelatedDualEdgePackets

noncomputable section
open MeasureTheory Set
namespace Favard.DualPower17
open DualRows

private theorem sum16_cast (f : Digit → ℕ) : (sum16 f:ℝ) = ∑ d, (f d:ℝ) := by
  simp [sum16,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem realRow_of_signed_integer_checks_general {r : Template} {u : ℝ} {bound low high : ℕ} {g : ℝ → ℝ}
    (hR : 0 < r.R) (hu : 1 ≤ u ∧ u ≤ 3/2)
    (hshift : ∀ d : Digit, (r.R:ℝ)*DualSpatial.shift u d ∈ Icc (lo r d:ℝ) (hi r d:ℝ))
    (hratio : ∀ x ∈ Ioo (-1:ℝ) 1,
      0 ≤ g x / DualSpatial.L u (g) x ∧
      g x / DualSpatial.L u (g) x ≤
        (ratio r ⌊4*(r.R:ℝ)*x⌋ : ℝ)/unit)
    (hedge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) →
      tangentNumerator unit (ratio r e)*cellWeight r (e/4) ≤
        (8*unit^3)*coefficientLimb low high e)
    (hcell : ∀ i : ℤ, -(r.R:ℤ) ≤ i → i < (r.R:ℤ) →
      sum16 (fun d => maxAt (coefficientLimb low high) (i-hi r d) (hi r d-lo r d).toNat) ≤
        160*bound*cellWeight r i) :
    DualSpatialReal.Row (17/8) u ((bound:ℝ)/100000) (DualRows.weight r) (g) := by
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
      DualRows.weight r x*(g x / DualSpatial.L u (g) x)^(25/8:ℝ) ≤ (maxes d:ℝ)/unit := by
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
    change DualRows.weight r x*(g x / DualSpatial.L u (g) x)^(25/8:ℝ) ≤ _
    rw [hw]
    exact (weighted_pow25_8_le_tangent (by decide : 0 < unit) (hratio x hx).1
      (hratio x hx).2 (hedge e h₁ h₂)).trans (by gcongr)
  have hnat : (∑ d, maxes d) ≤ 160*bound*cellWeight r i := by
    have hcast : ((∑ d, maxes d : ℕ):ℝ) ≤ ((160*bound*cellWeight r i:ℕ):ℝ) := by
      rw [Nat.cast_sum, ← sum16_cast]
      exact_mod_cast hcell i hi₁ hi₂
    exact_mod_cast hcast
  exact bounding_dual_sum _ _ hterm hnat

#print axioms realRow_of_signed_integer_checks_general
end Favard.DualPower17

namespace Favard.DualCorrelated
open DualRows (Template limb unit ratio cellWeight digit delta lo hi upper sum16)
structure EdgeChecked (r : Template) (M : ℕ) : Prop where
  size : r.R = r.D*M ∧ 0 < r.D ∧ (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M
  band : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  positive : ∀ k < M, 0 < limb r.ordinates k
  edge : ∀ e : ℤ, -4*(r.R:ℤ) ≤ e → e < 4*(r.R:ℤ) → 0 < ratio r e ∧
    ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y

theorem EdgeChecked.comparable {r : Template} {M : ℕ} (hc : EdgeChecked r M) :
    DualSpatial.Comparable (coarseProfile r M) := by
  let U := 1 + ∑ i : Fin M, (limb r.ordinates i.val:ℝ)
  have hU : 0 < U := by dsimp [U]; positivity
  have hM : (0:ℝ) < M := by exact_mod_cast hc.size.2.2.2
  refine ⟨(continuous_splineProfile _ _).measurable, 1, U*M, by norm_num, mul_pos hU hM, ?_⟩
  intro x
  apply splineProfile_tent_bounds hc.size.2.2.2
  intro k hk
  have h₀ : (1:ℝ) ≤ (limb r.ordinates k:ℝ) := by exact_mod_cast hc.positive k hk
  have h₁ : (limb r.ordinates k:ℝ) ≤ U := by
    have h := Finset.single_le_sum (f := fun i : Fin M => (limb r.ordinates i.val:ℝ))
      (fun i (_ : i ∈ Finset.univ) => by positivity) (Finset.mem_univ (⟨k,hk⟩ : Fin M))
    dsimp [U] at *
    linarith
  have h₂ : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  constructor
  · linarith only [h₀,(show 0 ≤ (k:ℝ)/M by positivity)]
  · rw [show U*M*(1-(k:ℝ)/M) = U*(M-k) by field_simp]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hU.le]

private theorem rpos {r : Template} {M : ℕ} (hc : EdgeChecked r M) : 0 < (r.R:ℝ) := by
  rw [hc.size.1,Nat.cast_mul]
  exact mul_pos (by exact_mod_cast hc.size.2.1) (by exact_mod_cast hc.size.2.2.2)

private theorem parameter_mem {r : Template} {M : ℕ} (hc : EdgeChecked r M)
    {u : ℝ} (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) : u ∈ Icc (1:ℝ) (3/2) := by
  have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hc.band.1
  have hB : 2*(r.B:ℝ) ≤ 3*(r.R:ℝ) := by exact_mod_cast hc.band.2.2
  exact ⟨(mul_le_mul_iff_right₀ (rpos hc)).mp (by linarith only [hu.1,hA]),
    (mul_le_mul_iff_right₀ (rpos hc)).mp (by linarith only [hu.2,hB])⟩

theorem EdgeChecked.ratio_bound {r : Template} {M : ℕ} (hc : EdgeChecked r M) {u x : ℝ}
    (hu : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hx : x ∈ Ioo (-1:ℝ) 1) :
    coarseProfile r M x / DualSpatial.L u (coarseProfile r M) x ≤
      (ratio r ⌊4*(r.R:ℝ)*x⌋:ℝ)/unit := by
  let X := 4*(r.R:ℝ)*x
  let Y := 2*(r.R:ℝ)*u
  let e := ⌊X⌋
  have hR := rpos hc
  have hxI : X ∈ Icc (e:ℝ) ((e:ℝ)+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hyI : Y ∈ Icc (2*(r.A:ℝ)) (2*(r.B:ℝ)) := by
    dsimp [Y]; exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have he₁ : -4*(r.R:ℤ) ≤ e := by
    apply Int.le_floor.mpr
    push_cast
    dsimp [X]; nlinarith only [mul_pos hR (sub_pos.mpr hx.1)]
  have he₂ : e < 4*(r.R:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    dsimp [X]; nlinarith only [mul_pos hR (sub_pos.mpr hx.2)]
  obtain ⟨hvp,hedge⟩ := hc.edge e he₁ he₂
  have hbound := profileRatio_of_integer hc.size.2.1 hc.size.2.2.1 _
    _ e M unit (ratio r e) (coarseKnots r M) hxI hyI (by decide) hvp hedge
  have hD : (r.D:ℝ) ≠ 0 := by exact_mod_cast hc.size.2.1.ne'
  have hR' : (r.R:ℝ) = (r.D:ℝ)*(M:ℝ) := by exact_mod_cast hc.size.1
  have heq : X/(4*(r.D:ℝ)) = (M:ℝ)*x := by dsimp [X]; rw [hR']; field_simp
  have hden : profileDenominator r.D M (fun k => (coarseKnots r M k:ℝ)) X Y =
      transfer u (coarseProfile r M) x := by
    dsimp [X,Y]
    rw [hR',← mul_assoc, show 2*((r.D:ℝ)*M)*u = 2*(r.D:ℝ)*M*u by ring]
    have hnonzero : (r.D:ℤ) ≠ 0 := by exact_mod_cast hc.size.2.1.ne'
    rw [funext (coarseProfile_eq r M)]
    simpa only [Int.cast_natCast] using
      profileDenominator_eq_transfer (r.D:ℤ) hnonzero M (fun k => (coarseKnots r M k:ℝ)) u x
  rw [heq,hden,← coarseProfile_eq] at hbound
  have hU := parameter_mem hc hu
  have hp : 0 < DualSpatial.L u (coarseProfile r M) x :=
    (hc.comparable.next hU.1 hU.2).pos
      (lt_of_lt_of_le (sub_pos.mpr (abs_lt.mpr hx)) (le_max_left _ _))
  apply (div_le_iff₀ hp).mpr
  unfold DualSpatial.L
  change _ ≤ (ratio r e:ℝ)/unit * _
  linarith only [hbound]

private theorem edgeOK_sound (r : Template) (M : ℕ) (e : ℤ) (hab : r.A ≤ r.B)
    (h : edgeOK r M e = true) :
    0 < ratio r e ∧ ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y := by
  unfold edgeOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro X hX Y hY₀ hY₁
  let j := (Y-2*(r.A:ℤ)).toNat
  have hj : j < 2*(r.B-r.A)+1 := by omega
  have hY : 2*(r.A:ℤ)+j = Y := by omega
  have hcmp := of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
  rcases hX with rfl|rfl
  · simpa only [hY,fastIntegerDenominator_eq] using hcmp.1
  · simpa only [hY,fastIntegerDenominator_eq] using hcmp.2

private theorem edge_reflect (r : Template) (M : ℕ) (e : ℤ) (hD : 0 < r.D)
    (he : 0 < ratio r (-e-1) ∧
      ∀ X : ℤ, X=(-e-1) ∨ X=(-e-1)+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
        2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
         ratio r (-e-1)*integerDenominator r.D M (coarseKnots r M) X Y) :
    0 < ratio r e ∧ ∀ X : ℤ, X=e ∨ X=e+1 → ∀ Y : ℤ, 2*(r.A:ℤ) ≤ Y → Y ≤ 2*(r.B:ℤ) →
      2*unit*integerSpline (4*r.D) (coarseKnots r M) X ≤
        ratio r e*integerDenominator r.D M (coarseKnots r M) X Y := by
  refine ⟨by simpa only [DualRows.ratio_reflect] using he.1, ?_⟩
  intro X hX Y hY₀ hY₁
  have hW (k : ℤ) : coarseKnots r M (-k) = coarseKnots r M k := by simp [coarseKnots]
  have hX' : -X=(-e-1) ∨ -X=(-e-1)+1 := by omega
  simpa only [DualRows.ratio_reflect,integerSpline_even (by omega : 0 < 4*r.D) _ hW,
    integerDenominator_even hD _ _ hW] using he.2 (-X) hX' Y hY₀ hY₁

end Favard.DualCorrelated

namespace Favard.DualCorrelated

theorem edgeChecked_of_nonnegative (r : DualRows.Template) (M : ℕ)
    (hsize : r.R = r.D*M ∧ 0 < r.D ∧ (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M)
    (hband : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : ∀ k < M, 0 < DualRows.limb r.ordinates k)
    (he : ∀ e : ℕ, e < 4*r.R → edgeOK r M e = true) : EdgeChecked r M := by
  refine ⟨hsize,hband,hp,?_⟩
  intro e hlo hhi
  have pos (j : ℤ) (hj : 0 ≤ j) (hj' : j < 4*(r.R:ℤ)) : edgeOK r M j = true := by
    simpa only [Int.toNat_of_nonneg hj] using he j.toNat (by omega)
  by_cases he' : 0 ≤ e
  · exact edgeOK_sound r M e hband.2.1.le (pos e he' hhi)
  · exact edge_reflect r M e hsize.2.1
      (edgeOK_sound r M (-e-1) hband.2.1.le (pos (-e-1) (by omega) (by omega)))

end Favard.DualCorrelated

namespace Favard.DualPower17
open DualRows

structure WeightGeometry (r : Template) : Prop where
  size : 0 < r.R
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  posWeight : ∀ {k : ℕ}, k < r.R → 0 < cellWeight r k

theorem weight_bounds_of_weight_geometry {r : Template} (hc : WeightGeometry r) (x : ℝ) :
    1 ≤ DualRows.weight r x ∧ DualRows.weight r x ≤ 4294967296 := by
  let k := edgeAbs ⌊r.R*x⌋
  by_cases h : k < r.R
  · have h' := hc.posWeight h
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

theorem weight_ok_of_weight_geometry {r : Template} (hc : WeightGeometry r) : DualSpatial.Weight (DualRows.weight r) := by
  have hm : Measurable (fun k : ℤ => ((cellWeight r k:ℕ):ℝ)) := measurable_of_countable _
  exact ⟨hm.comp (Int.measurable_floor.comp (by fun_prop)), fun x => by linarith [(weight_bounds_of_weight_geometry hc x).1],
    4294967296, fun x => (weight_bounds_of_weight_geometry hc x).2⟩

theorem shift_mem_of_weight_geometry {r : Template} (hc : WeightGeometry r) {u : ℝ}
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

theorem correlated_inverseMoment {r : Template} {M bound low high : ℕ}
    (hc : DualCorrelated.EdgeChecked r M) (hg : WeightGeometry r)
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
    (fun _ => DualRows.weight r) (fun _ => DualCorrelated.coarseProfile r M)
    (fun _ => weight_ok_of_weight_geometry hg) (fun _ => hc.comparable) ?_ hε hε' ?_
  · intro z hz
    have hR : 0 < (r.R:ℝ) := by exact_mod_cast hg.size
    have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hg.range.1
    have hB : 2*((r.B:ℝ)) ≤ 3*((r.R:ℝ)) := by exact_mod_cast hg.range.2.2
    have h₁ : 1 ≤ 3*z := by
      by_contra! hh
      nlinarith only [hA,hz.1,mul_pos hR (sub_pos.mpr hh)]
    have h₂ : 3*z ≤ 3/2 := by
      by_contra! hh
      nlinarith only [hB,hz.2,mul_pos hR (sub_pos.mpr hh)]
    refine ⟨h₁,h₂,(),realRow_of_signed_integer_checks_general (low := low) (high := high) hg.size ⟨h₁,h₂⟩
      (shift_mem_of_weight_geometry hg hz) ?_ ?_ ?_⟩
    · intro x hx
      exact ⟨div_nonneg (hc.comparable.nonneg x) ((hc.comparable.next h₁ h₂).nonneg x),
        hc.ratio_bound hz hx⟩
    · intro e h₀ h₁
      by_cases h : 0 ≤ e
      · simpa only [Int.toNat_of_nonneg h] using hedge e.toNat (by omega)
      · let k := (-e-1).toNat
        have he : e = -(k:ℤ)-1 := by dsimp [k]; omega
        have hk : k < 4*r.R := by dsimp [k]; omega
        rw [he, ratio_reflect, coefficientLimb_reflect,
          show (-(k:ℤ)-1)/4 = -((k:ℤ)/4)-1 by omega, cellWeight_reflect]
        exact hedge k hk
    · intro i h₀ h₁
      by_cases h : 0 ≤ i
      · simpa only [Int.toNat_of_nonneg h] using hcell i.toNat (by omega)
      · let k := (-i-1).toNat
        have hi : i = -(k:ℤ)-1 := by dsimp [k]; omega
        have hk : k < r.R := by dsimp [k]; omega
        rw [hi, tangentCellSum_reflect, cellWeight_reflect]
        exact hcell k hk
  · exact fun _ => ⟨1,by norm_num,fun x _ => (weight_bounds_of_weight_geometry hg x).1⟩

#print axioms correlated_inverseMoment
#print axioms Favard.DualCorrelated.edgeChecked_of_nonnegative
end Favard.DualPower17

namespace Favard.DualPower17
open DualRows PackedLanes

structure CorrelatedScalarChecked (r : Template) (M bound low high : ℕ) : Prop where
  size : 0 < r.R ∧ r.R % 128 = 0
  coarse : r.R = r.D*M ∧ 0 < r.D ∧ (12:ℤ) ∣ (r.D:ℤ) ∧ 0 < M
  spacing : r.D ≤ 2^32
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  coarse_positive : ∀ k < M, 0 < limb r.ordinates k
  endpoint : limb r.ordinates M = 0
  width : ∀ d : Digit, 128+(hi r d-lo r d).toNat ≤ 256
  bound_ok : bound ≤ 200000
  positive : PacketProofs (fun k => checkRange (fun j => decide (0 < cellWeight r j)) (128*k) 128 = true) (r.R/128)
  ratio : PacketProofs (fun k => DualCorrelated.edgePacketOK r 128 (128*k) = true) (4*r.R/128)
  coefficients : PacketProofs (fun k => scalarCoefficientPacketOK r low high 128 (128*k) = true) (4*r.R/128)
  cells : PacketProofs (fun k => tangentCellPacketOK r low high bound 128 (128*k) = true) (r.R/128)

theorem CorrelatedScalarChecked.inverseMoment {r : Template} {M bound low high : ℕ}
    (hc : CorrelatedScalarChecked r M bound low high)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ {z : ℝ | (r.R:ℝ)*(3*z) ∈ Icc (r.A:ℝ) (r.B:ℝ)}, ∀ b : ℕ,
      IntegrableOn (fun x => (frozenTail b z x)⁻¹^(17/8:ℝ)) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail b z x)⁻¹^(17/8:ℝ)) ≤ C*((bound:ℝ)/100000)^b := by
  have hsize := hc.size.2
  have hgeom : WeightGeometry r := by
    refine ⟨hc.size.1,hc.range,?_⟩
    intro j hj
    have hp := packetProofs_at hc.positive (k := j/128) (by omega)
    have ht := List.all_eq_true.mp hp (j%128) (List.mem_range.mpr (by omega))
    have hidx : 128*(j/128)+j%128 = j := by omega
    rw [hidx] at ht
    exact of_decide_eq_true ht
  have hcor : DualCorrelated.EdgeChecked r M := by
    refine DualCorrelated.edgeChecked_of_nonnegative r M hc.coarse hc.range hc.coarse_positive ?_
    intro j hj
    have hp := packetProofs_at hc.ratio (k := j/128) (by omega)
    have ht := DualCorrelated.edgePacketOK_sound hc.coarse.1 hc.coarse.2.1 hc.spacing hc.endpoint
      (by decide : (128:ℕ)≤256) hp (i := j%128) (by omega)
    have hidx : 128*(j/128)+j%128 = j := by omega
    simpa only [hidx] using ht
  refine correlated_inverseMoment (low := low) (high := high) hcor hgeom ?_ ?_ hε hε'
  · intro j hj
    have hp := packetProofs_at hc.coefficients (k := j/128) (by omega)
    have ht := scalarCoefficientPacket_sound (by decide : (128:ℕ)≤256) hp
      (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht
  · intro j hj
    have hp := packetProofs_at hc.cells (k := j/128) (by omega)
    have hs : ((128:ℤ)*((j/128:ℕ):ℤ)).toNat+128 ≤ r.R := by omega
    have ht := tangentCellPacket_sound hc.range.2.1.le hc.bound_ok (by positivity)
      (by decide : (128:ℕ)≤256) hs hc.width hp (i := j%128) (by omega)
    have hidx : 128*((j/128:ℕ):ℤ)+((j%128:ℕ):ℤ) = j := by omega
    simpa only [hidx] using ht

#print axioms CorrelatedScalarChecked.inverseMoment
end Favard.DualPower17
