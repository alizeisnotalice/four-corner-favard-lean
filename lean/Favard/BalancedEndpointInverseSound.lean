import Favard.BalancedEndpointInverseData
import Favard.DualSpatial
import Favard.SplineGrid
import Mathlib.MeasureTheory.Function.Floor

/-! The interval-box certificate for compact spatial fifth inverse moments. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedEndpointInverse

theorem slide_lower (w : ℤ → ℝ) (e l h : ℤ) {a b t s : ℝ}
    (ht : t ∈ Ico 0 1) (hs : s ∈ Icc (l:ℝ) (h:ℝ))
    (h₀ : ∀ j : ℤ, l ≤ j → j ≤ h → a ≤ w (e+j))
    (h₁ : ∀ j : ℤ, l ≤ j → j ≤ h → b ≤ w (e+1+j)) :
    (1-t)*a+t*b ≤ knotSpline w ((e:ℝ)+t+s) := by
  let j := ⌊t+s⌋
  let v := t+s-j
  have hj : (j:ℝ) ≤ t+s := Int.floor_le _
  have hj' : t+s < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hv : v ∈ Icc 0 1 := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hjl : l ≤ j := Int.le_floor.mpr (by linarith [hs.1,ht.1])
  have hjh : j ≤ h := by
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith [hs.2,ht.2]
  rw [show (e:ℝ)+t+s = ((e+j:ℤ):ℝ)+v by dsimp [v]; push_cast; ring, knotSpline_cell w _ hv]
  have ha := h₀ j hjl hjh
  have hb : b ≤ w (e+j+1) := by simpa only [add_right_comm e j 1] using h₁ j hjl hjh
  by_cases hL : j=l
  · have hvt : t ≤ v := by dsimp [v]; rw [hL]; linarith [hs.1]
    by_cases hH : j=h
    · have hh : v = t := by
        have hl' : (j:ℝ)=l := by rw [hL]
        have hh' : (j:ℝ)=h := by rw [hH]
        dsimp [v]; linarith [hs.1,hs.2]
      rw [hh]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left hb ht.1)
    have ha' : a ≤ w (e+j+1) := by simpa only [add_assoc] using h₀ (j+1) (by omega) (by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr hvt) (sub_nonneg.mpr ha'), mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  have hb' : b ≤ w (e+j) := by
    have hh := h₁ (j-1) (by omega) (by omega)
    simpa only [show e+1+(j-1)=e+j by ring] using hh
  by_cases hH : j=h
  · have hvt : v ≤ t := by dsimp [v]; rw [hH]; linarith [hs.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr hvt) (sub_nonneg.mpr hb'), mul_nonneg hv.1 (sub_nonneg.mpr hb)]
  have ha' : a ≤ w (e+j+1) := by simpa only [add_assoc] using h₀ (j+1) (by omega) (by omega)
  have hA : a ≤ (1-v)*w (e+j) + v*w (e+j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr ha),mul_nonneg hv.1 (sub_nonneg.mpr ha')]
  have hB : b ≤ (1-v)*w (e+j) + v*w (e+j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hb'),mul_nonneg hv.1 (sub_nonneg.mpr hb)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hA), mul_nonneg ht.1 (sub_nonneg.mpr hB)]

theorem minAt_le (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    minAt v i n ≤ v (i+k) := by
  induction n with
  | zero => simp_all [minAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (min_le_right _ _).trans (ih (by omega))
    · exact min_le_left _ _

theorem le_maxAt (v : ℤ → ℕ) (i : ℤ) {k n : ℕ} (hk : k ≤ n) :
    v (i+k) ≤ maxAt v i n := by
  induction n with
  | zero => simp_all [maxAt]
  | succ n ih =>
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (ih (by omega)).trans (le_max_right _ _)
    · exact le_max_left _ _

theorem lower_le (r : Template) (e j : ℤ) (d : Digit) (hl : lo r d ≤ j) (hh : j ≤ hi r d) :
    lower r e d ≤ knot r (e+j) := by
  have hn : (j - lo r d).toNat ≤ (hi r d - lo r d).toNat := by omega
  have h := minAt_le (knot r) (e+lo r d) hn
  simpa only [lower, show e+lo r d+((j-lo r d).toNat:ℤ) = e+j by omega] using h

theorem upper_ge (r : Template) (i e : ℤ) (d : Digit) (hl : i-hi r d ≤ e) (hh : e ≤ i-lo r d) :
    cellWeight r (e/4)*ratio r e^6 ≤ upper r i d := by
  have hn : (e-(i-hi r d)).toNat ≤ (hi r d-lo r d).toNat := by omega
  have h := le_maxAt (fun k => cellWeight r (k/4)*ratio r k^6) (i-hi r d) hn
  simpa only [upper, show i-hi r d+((e-(i-hi r d)).toNat:ℤ) = e by omega] using h


theorem checkedBlocks_at {t : ℕ → Bool} {n : ℕ} (h : checkedBlocks t n) {k : ℕ}
    (hk : k < 32*n) : t k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk' : k < 32*n
    · exact ih h.1 hk'
    · have ha := List.all_eq_true.mp h.2 (k-32*n) (List.mem_range.mpr (by omega : k-32*n < 32))
      simpa only [Nat.add_sub_of_le (by omega : 32*n ≤ k)] using ha

theorem Checked.posKnot {r : Template} {num den : ℕ} (hc : Checked r num den) {k : ℕ} (hk : k < r.R) :
    0 < knot r k ∧ 0 < cellWeight r k := by
  have h := checkedBlocks_at hc.positive (k := k) (by have := hc.size.2; omega)
  exact of_decide_eq_true h

theorem Checked.edge {r : Template} {num den : ℕ} (hc : Checked r num den) {e : ℤ}
    (h₁ : -4*(r.R:ℤ) ≤ e) (h₂ : e < 4*(r.R:ℤ)) : ratioOK r e = true := by
  have hm := hc.size.2
  by_cases h : 0 ≤ e
  · have ht := checkedBlocks_at hc.edges (k := e.toNat) (by omega)
    simp only [edgeTest,Bool.and_eq_true] at ht
    simpa only [Int.toNat_of_nonneg h] using ht.1
  · have ht := checkedBlocks_at hc.edges (k := (-1-e).toNat) (by omega)
    simp only [edgeTest,Bool.and_eq_true] at ht
    simpa only [show -((-1-e).toNat:ℤ)-1 = e by omega] using ht.2

theorem Checked.cell {r : Template} {num den : ℕ} (hc : Checked r num den) {i : ℤ}
    (h₁ : -(r.R:ℤ) ≤ i) (h₂ : i < (r.R:ℤ)) : dualOK r i num den = true := by
  have hm := hc.size.2
  by_cases h : 0 ≤ i
  · have ht := checkedBlocks_at hc.cells (k := i.toNat) (by omega)
    simp only [cellTest,Bool.and_eq_true] at ht
    simpa only [Int.toNat_of_nonneg h] using ht.1
  · have ht := checkedBlocks_at hc.cells (k := (-1-i).toNat) (by omega)
    simp only [cellTest,Bool.and_eq_true] at ht
    simpa only [show -((-1-i).toNat:ℤ)-1 = i by omega] using ht.2

def profile (r : Template) (x : ℝ) := knotSpline (fun k => (knot r k:ℝ)) (r.R*x)
def weight (r : Template) (x : ℝ) : ℝ := cellWeight r ⌊r.R*x⌋

theorem Checked.comparable {r : Template} {num den : ℕ} (hc : Checked r num den) : DualSpatial.Comparable (profile r) := by
  let R := (r.R:ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hc.size.1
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
  apply splineProfile_tent_bounds hc.size.1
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

theorem Checked.weight_bounds {r : Template} {num den : ℕ} (hc : Checked r num den) (x : ℝ) :
    1 ≤ weight r x ∧ weight r x ≤ 4294967296 := by
  let k := edgeAbs ⌊r.R*x⌋
  by_cases h : k < r.R
  · have h' := (hc.posKnot h).2
    have hk : edgeAbs (k:ℤ) = k := by simp [edgeAbs]
    simp only [cellWeight,hk,h,↓reduceIte] at h'
    have he : weight r x = (chunkLimb r.weights k:ℝ) := by
      change ((if k < r.R then _ else 1 : ℕ):ℝ) = _
      simp only [h,↓reduceIte]; rfl
    have hlt := Nat.mod_lt ((r.weights (k/256)) >>> (32*(k%256))) (by decide : 0 < 4294967296)
    change _ < _ at hlt
    rw [he]
    constructor
    · exact_mod_cast h'
    · exact_mod_cast hlt.le
  · have he : weight r x = 1 := by change ((if k < r.R then _ else 1 : ℕ):ℝ) = _; simp [h]
    rw [he]; norm_num

theorem Checked.weight_ok {r : Template} {num den : ℕ} (hc : Checked r num den) : DualSpatial.Weight (weight r) := by
  have hm : Measurable (fun k : ℤ => ((cellWeight r k:ℕ):ℝ)) := measurable_of_countable _
  exact ⟨hm.comp (Int.measurable_floor.comp (by fun_prop)), fun x => by linarith [(hc.weight_bounds x).1],
    4294967296, fun x => (hc.weight_bounds x).2⟩

theorem numerator_correct (r : Template) (e : ℤ) :
    (numerator r e:ℝ) = 4*knotSpline (fun k => (knot r k:ℝ)) ((e:ℝ)/4) := by
  have hm : 0 ≤ e%4 ∧ e%4 < 4 := ⟨by omega,by omega⟩
  have hm₀ : (0:ℝ) ≤ ((e%4:ℤ):ℝ) := by exact_mod_cast hm.1
  have hm₁ : ((e%4:ℤ):ℝ) < 4 := by exact_mod_cast hm.2
  have ht : ((e%4:ℤ):ℝ)/4 ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have he : (e:ℝ)/4 = ((e/4:ℤ):ℝ)+((e%4:ℤ):ℝ)/4 := by
    have h : e = e/4*4+e%4 := by omega
    exact_mod_cast (show (e:ℝ)/4 = ((e/4:ℤ):ℝ)+((e%4:ℤ):ℝ)/4 by
      have hh : (e:ℝ) = ((e/4:ℤ):ℝ)*4+((e%4:ℤ):ℝ) := by exact_mod_cast h
      linarith)
  rw [he,knotSpline_cell _ _ ht,numerator]
  push_cast [Nat.cast_sub (show (e%4).toNat ≤ 4 by omega)]
  rw [show ((e%4).toNat:ℝ) = ((e%4:ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg hm.1]
  ring

theorem shift_mem {r : Template} {num den : ℕ} (hc : Checked r num den) {u : ℝ}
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

private theorem sum16_real (v : Digit → ℕ) : (sum16 v:ℝ) = ∑ d, (v d:ℝ) := by
  simp [sum16,Fintype.sum_prod_type,Fin.sum_univ_succ]; ring

theorem Checked.ratio_bound {r : Template} {num den : ℕ} (hc : Checked r num den) {u x : ℝ}
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hx : x ∈ Ioo (-1:ℝ) 1) :
    let e := ⌊4*(r.R:ℝ)*x⌋
    (profile r x)/(DualSpatial.L u (profile r) x) ≤ (ratio r e:ℝ)/unit := by
  let e := ⌊4*(r.R:ℝ)*x⌋
  let t := 4*(r.R:ℝ)*x-e
  let w := fun k : ℤ => (knot r k:ℝ)
  have hR : 0 < (r.R:ℝ) := by exact_mod_cast hc.size.1
  have hu₁ : 1 ≤ u := by
    have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hc.range.1
    nlinarith only [hA,hU.1,mul_pos hR (show 0 < 1 by norm_num)]
  have hu₂ : u ≤ 3/2 := by
    have hB : 2*(r.B:ℝ) ≤ 3*(r.R:ℝ) := by exact_mod_cast hc.range.2.2
    by_contra! hu; nlinarith only [hB,hU.2,mul_pos hR (sub_pos.mpr hu)]
  have he₀ : (e:ℝ) ≤ 4*(r.R:ℝ)*x := Int.floor_le _
  have he₁ : 4*(r.R:ℝ)*x < (e:ℝ)+1 := Int.lt_floor_add_one _
  have ht : t ∈ Ico 0 1 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have h₁ : -4*(r.R:ℤ) ≤ e := by
    apply Int.le_floor.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hx.1)]
  have h₂ : e < 4*(r.R:ℤ) := by
    apply Int.floor_lt.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hx.2)]
  have he := of_decide_eq_true (hc.edge h₁ h₂)
  let v := (ratio r e:ℝ)
  have hleft : (unit:ℝ)*(numerator r e:ℝ) ≤ v*(sum16 (lower r e):ℝ) := by dsimp [v]; exact_mod_cast he.1
  have hright : (unit:ℝ)*(numerator r (e+1):ℝ) ≤ v*(sum16 (lower r (e+1)):ℝ) := by dsimp [v]; exact_mod_cast he.2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hden (d : Digit) : (1-t)*(lower r e d:ℝ)+t*(lower r (e+1) d:ℝ) ≤
      profile r (4*x+DualSpatial.shift u d) := by
    apply le_trans (slide_lower w e (lo r d) (hi r d) ht (shift_mem hc hU d)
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
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← sum16_real] at hd
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hleft),
      mul_nonneg ht.1 (sub_nonneg.mpr hright), mul_nonneg hv (sub_nonneg.mpr hd)]
  have hpos : 0 < DualSpatial.L u (profile r) x :=
    (hc.comparable.next hu₁ hu₂).pos (lt_of_lt_of_le (sub_pos.mpr (abs_lt.mpr hx)) (le_max_left _ _))
  apply (div_le_div_iff₀ hpos (by norm_num [unit] : (0:ℝ)<unit)).mpr
  rw [DualSpatial.L_eq_sum]
  change _ ≤ v * _
  linarith only [hp]


/-- The finite row implies the continuous dual inequality at every interior spatial
point, including grid walls, with the signed-floor convention for the weight. -/
theorem Checked.pointwiseAt {r : Template} {num den : ℕ} (hc : Checked r num den)
    (hden : 0 < den) {u y : ℝ}
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hy : y ∈ Ioo (-1:ℝ) 1) :
    DualSpatial.dual u (DualSpatial.coeff 5 u (weight r) (profile r)) y ≤
      ((num:ℝ)/den)*weight r y := by
  let i := ⌊(r.R:ℝ)*y⌋
  have hR : 0 < (r.R:ℝ) := by exact_mod_cast hc.size.1
  have hu₁ : 1 ≤ u := by
    have hA : (r.R:ℝ) ≤ r.A := by exact_mod_cast hc.range.1
    by_contra! h; nlinarith only [hA,hU.1,mul_pos hR (sub_pos.mpr h)]
  have hu₂ : u ≤ 3/2 := by
    have hB : 2*(r.B:ℝ) ≤ 3*(r.R:ℝ) := by exact_mod_cast hc.range.2.2
    by_contra! h; nlinarith only [hB,hU.2,mul_pos hR (sub_pos.mpr h)]
  have hdigit (k : Fin 4) : transferDigit u k ∈ Icc (0:ℝ) 3 := by
    fin_cases k
    · change 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 3; norm_num
    · change 0 ≤ u ∧ u ≤ 3; constructor <;> linarith
    · change 0 ≤ 3-u ∧ 3-u ≤ 3; constructor <;> linarith
    · change 0 ≤ (3:ℝ) ∧ (3:ℝ) ≤ 3; norm_num
  have hi₁ : -(r.R:ℤ) ≤ i := by
    apply Int.le_floor.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hy.1)]
  have hi₂ : i < (r.R:ℤ) := by
    apply Int.floor_lt.mpr; push_cast; nlinarith only [mul_pos hR (sub_pos.mpr hy.2)]
  have hm₁ : (i:ℝ) ≤ r.R*y := Int.floor_le _
  have hm₂ : r.R*y < (i:ℝ)+1 := Int.lt_floor_add_one _
  have hunit : 0 < (unit:ℝ) := by norm_num [unit]
  have hterm (d : Digit) :
      (unit:ℝ)^6 * DualSpatial.coeff 5 u (weight r) (profile r) ((y-DualSpatial.shift u d)/4) ≤
      (upper r i d:ℝ) := by
    let x := (y-DualSpatial.shift u d)/4
    let e := ⌊4*(r.R:ℝ)*x⌋
    have hx : x ∈ Ioo (-1:ℝ) 1 := by
      dsimp [x,DualSpatial.shift]
      constructor <;> linarith [(hdigit d.1).1,(hdigit d.1).2,(hdigit d.2).1,(hdigit d.2).2,hy.1,hy.2]
    have hshift := shift_mem hc hU d
    have he' : 4*(r.R:ℝ)*x = (r.R:ℝ)*y-(r.R:ℝ)*DualSpatial.shift u d := by dsimp [x]; ring
    have he₀ : i-hi r d ≤ e := by
      apply Int.le_floor.mpr; rw [he']; push_cast; linarith [hshift.2]
    have he₁ : e ≤ i-lo r d := by
      apply Int.lt_add_one_iff.mp
      apply Int.floor_lt.mpr; rw [he']; push_cast; linarith [hshift.1]
    have hw : weight r x = (cellWeight r (e/4):ℝ) := by
      dsimp [weight,e]; congr 2
      have hh := Int.floor_div_natCast (4*(r.R:ℝ)*x) 4
      norm_num only [Nat.cast_ofNat] at hh
      rw [← hh]
      congr 1; ring
    have hrat := hc.ratio_bound hU hx
    have hrat' : (unit:ℝ) * (profile r x / DualSpatial.L u (profile r) x) ≤ (ratio r e:ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hunit).mp hrat
    have hnn := div_nonneg (hc.comparable.nonneg x) ((hc.comparable.next hu₁ hu₂).nonneg x)
    have hp := pow_le_pow_left₀ (mul_nonneg hunit.le hnn) hrat' 6
    have hh := mul_le_mul_of_nonneg_left hp (hc.weight_ok.nonneg x)
    rw [mul_pow] at hh
    have h₁ : (unit:ℝ)^6 * DualSpatial.coeff 5 u (weight r) (profile r) x ≤
        (cellWeight r (e/4):ℝ) * (ratio r e:ℝ)^6 := by
      convert hh using 1
      · unfold DualSpatial.coeff; ring
      · rw [hw]
    exact h₁.trans (by exact_mod_cast upper_ge r i e d he₀ he₁)
  have hs := Finset.sum_le_sum (fun d (_ : d ∈ (Finset.univ : Finset Digit)) => hterm d)
  rw [← Finset.mul_sum, ← sum16_real] at hs
  have hcert := of_decide_eq_true (hc.cell hi₁ hi₂)
  have hcert' : (den:ℝ)*(sum16 (upper r i):ℝ) ≤ num*16*(unit:ℝ)^6*weight r y := by
    change _ ≤ (num:ℝ)*16*(unit:ℝ)^6*(cellWeight r i:ℝ)
    exact_mod_cast hcert
  have hd : (0:ℝ) < (den:ℝ) := by exact_mod_cast hden
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  unfold DualSpatial.dual
  have hprod := mul_le_mul_of_nonneg_left hs hd.le
  norm_num [unit] at hprod hcert'
  nlinarith only [hprod,hcert']

theorem Checked.rowAt {r : Template} {num den : ℕ} (hc : Checked r num den)
    (hden : 0 < den) {u : ℝ} (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) :
    DualSpatial.Row 5 u ((num:ℝ)/den) (weight r) (profile r) :=
  (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun _ hy => hc.pointwiseAt hden hU hy)

theorem Checked.pointwise {r : Template} (hc : Checked r) {u y : ℝ}
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) (hy : y ∈ Ioo (-1:ℝ) 1) :
    DualSpatial.dual u (DualSpatial.coeff 5 u (weight r) (profile r)) y ≤
      (23/10:ℝ)*weight r y :=
  hc.pointwiseAt (by decide) hU hy

theorem Checked.row {r : Template} (hc : Checked r) {u : ℝ}
    (hU : (r.R:ℝ)*u ∈ Icc (r.A:ℝ) (r.B:ℝ)) :
    DualSpatial.Row 5 u (23/10) (weight r) (profile r) :=
  hc.rowAt (by decide) hU

end Favard.BalancedEndpointInverse
