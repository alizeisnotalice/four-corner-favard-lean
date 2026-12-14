import Favard.BalancedPositiveCertData
import Favard.SplineGrid
import Mathlib.MeasureTheory.Function.Floor

/-! The archived compact spline and integer interpolation at the jump endpoints. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedPositiveCert

def Envelope.coarse (r : Envelope) (k : ℤ) : ℝ := r.ord.get k.natAbs

def Envelope.profile (r : Envelope) : ℝ → ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun x => (spacing:ℝ)*knotSpline r.coarse ((mesh:ℝ)*x))

private theorem spline_nonneg {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k) (x : ℝ) : 0 ≤ knotSpline w x := by
  let k := ⌊x⌋
  let t := x-(k:ℝ)
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by
    change x-(⌊x⌋:ℤ) ≤ (1:ℝ)
    linarith only [Int.lt_floor_add_one x]⟩
  rw [show x = (k:ℝ)+t by dsimp [t]; ring, knotSpline_cell _ _ ht]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hw k)) (mul_nonneg ht.1 (hw (k+1)))

theorem Envelope.profile_nonneg (r : Envelope) (x : ℝ) : 0 ≤ r.profile x := by
  by_cases h : x∈Icc (-1:ℝ) 1
  · rw [Envelope.profile,indicator_of_mem h]
    exact mul_nonneg (by positivity) (spline_nonneg (fun k => by unfold Envelope.coarse; positivity) _)
  · rw [Envelope.profile,indicator_of_notMem h]

theorem Envelope.profile_measurable (r : Envelope) : Measurable r.profile :=
  (measurable_const.mul ((continuous_knotSpline _).measurable.comp (measurable_const.mul measurable_id))).indicator
    measurableSet_Icc

theorem Envelope.profile_vanish (r : Envelope) {x : ℝ} (hx : x∉Icc (-1:ℝ) 1) : r.profile x = 0 := by
  rw [Envelope.profile,indicator_of_notMem hx]

/-- The endpoint at either jump is the full closed-support value. -/
theorem Envelope.knot_coarse (r : Envelope) {e : ℤ} (he : e.natAbs ≤ 4*R) :
    (r.knot e:ℝ) = (spacing:ℝ)*knotSpline r.coarse ((e:ℝ)/spacing) := by
  let n := e.natAbs
  let q := n/spacing
  let j := n%spacing
  have hj : j < spacing := Nat.mod_lt _ (by decide)
  have heq : n = spacing*q+j := (Nat.mod_add_div n spacing).symm.trans (Nat.add_comm _ _)
  have heqR : (n:ℝ) = spacing*(q:ℝ)+j := by exact_mod_cast heq
  have ht : (j:ℝ)/spacing ∈ Icc 0 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact_mod_cast hj.le
  have hsplit : (n:ℝ)/spacing = ((q:ℤ):ℝ)+(j:ℝ)/spacing := by
    rw [Int.cast_natCast,heqR]
    norm_num [spacing]
    ring
  have heven : knotSpline r.coarse ((e:ℝ)/spacing) = knotSpline r.coarse ((n:ℝ)/spacing) := by
    have hAbs : (n:ℝ) = |(e:ℝ)| := by dsimp only [n]; rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hAbs]
    rcases le_total 0 (e:ℝ) with he₀|he₀
    · rw [abs_of_nonneg he₀]
    · rw [abs_of_nonpos he₀,neg_div,knotSpline_even _ (fun k => by simp [Envelope.coarse])]
  rw [heven,hsplit,knotSpline_cell _ (q:ℤ) ht]
  simp only [Envelope.knot,he,↓reduceIte]
  change (((spacing-j)*r.ord.get q+j*r.ord.get (q+1):ℕ):ℝ) = _
  have hq1 : ((q:ℤ)+1).natAbs = q+1 := by
    rw [show (q:ℤ)+1=((q+1:ℕ):ℤ) by push_cast; ring,Int.natAbs_natCast]
  simp only [Envelope.coarse,Int.natAbs_natCast,hq1]
  push_cast [Nat.cast_sub hj.le]
  norm_num [spacing]
  ring

/-- Both the denominator mesh and the coarser numerator mesh refine the same spline. -/
theorem Envelope.profile_refine (r : Envelope) (k d D : ℤ) (hd : 0 < d) (hD : 0 < D)
    (hdD : d*D = spacing) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hlo : -4*(R:ℤ) ≤ d*k) (hhi : d*(k+1) ≤ 4*(R:ℤ)) :
    r.profile ((d:ℝ)*((k:ℝ)+t)/(4*(R:ℝ))) =
      (1-t)*(r.knot (d*k):ℝ)+t*(r.knot (d*(k+1)):ℝ) := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast hD
  have hprod : (d:ℝ)*D = spacing := by exact_mod_cast hdD
  have hlo₀ : -4*(R:ℝ) ≤ (d:ℝ)*k := by exact_mod_cast hlo
  have hhi₀ : (d:ℝ)*((k:ℝ)+1) ≤ 4*(R:ℝ) := by
    have h : ((d*(k+1):ℤ):ℝ) ≤ ((4*(R:ℤ):ℤ):ℝ) := Int.cast_le.mpr hhi
    push_cast at h
    norm_num [R] at h ⊢
    exact h
  have hx : (d:ℝ)*((k:ℝ)+t)/(4*(R:ℝ)) ∈ Icc (-1:ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hlo₀,mul_nonneg hd₀.le ht.1]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hhi₀,mul_le_mul_of_nonneg_left ht.2 hd₀.le]
  have hmono : d*k ≤ d*(k+1) := mul_le_mul_of_nonneg_left (by omega) hd.le
  have hkm : (d*k).natAbs ≤ 4*R := by omega
  have hkM : (d*(k+1)).natAbs ≤ 4*R := by omega
  rw [Envelope.profile, indicator_of_mem hx, r.knot_coarse hkm, r.knot_coarse hkM]
  push_cast
  have hl : (mesh:ℝ) * ((d:ℝ)*((k:ℝ)+t)/(4*(R:ℝ))) = ((k:ℝ)+t)/D := by
    norm_num [mesh,R,spacing] at hprod ⊢
    field_simp
    nlinarith only [congrArg (fun z : ℝ => z*((k:ℝ)+t)) hprod]
  have he (s : ℝ) : (d:ℝ)*s/spacing = s/D := by
    field_simp
    nlinarith only [congrArg (fun z : ℝ => z*s) hprod]
  change (spacing:ℝ)*knotSpline r.coarse ((mesh:ℝ)*((d:ℝ)*((k:ℝ)+t)/(4*(R:ℝ)))) =
    (1-t)*((spacing:ℝ)*knotSpline r.coarse ((d:ℝ)*(k:ℝ)/spacing)) +
      t*((spacing:ℝ)*knotSpline r.coarse ((d:ℝ)*((k:ℝ)+1)/spacing))
  rw [hl,he,he,knotSpline_refine _ hD k ht]
  ring

theorem Envelope.profile_le_shiftSpline (r : Envelope) (X : ℝ) :
    r.profile (X/R) ≤ knotSpline (fun j => (r.knot (4*j):ℝ)) X := by
  by_cases h : X/(R:ℝ)∈Icc (-1:ℝ) 1
  · have hlo : -(R:ℝ) ≤ X := by
      have := (le_div_iff₀ (show 0 < (R:ℝ) by positivity)).mp h.1
      linarith
    have hhi : X ≤ (R:ℝ) := by
      have := (div_le_iff₀ (show 0 < (R:ℝ) by positivity)).mp h.2
      linarith
    let k : ℤ := min ⌊X⌋ ((R:ℤ)-1)
    let t := X-(k:ℝ)
    have hk₀ : -(R:ℤ) ≤ k := by
      exact le_min (Int.le_floor.mpr (by push_cast; exact hlo)) (by norm_num [R])
    have hk₁ : k+1 ≤ (R:ℤ) := by have := min_le_right ⌊X⌋ ((R:ℤ)-1); dsimp [k]; omega
    have ht₀ : 0 ≤ t := by
      have hk : (k:ℝ) ≤ (⌊X⌋:ℤ) := by exact_mod_cast (min_le_left ⌊X⌋ ((R:ℤ)-1))
      exact sub_nonneg.mpr (hk.trans (Int.floor_le _))
    have ht₁ : t ≤ 1 := by
      rcases min_choice ⌊X⌋ ((R:ℤ)-1) with hh|hh
      · change X-(min ⌊X⌋ ((R:ℤ)-1):ℤ) ≤ (1:ℝ)
        rw [hh]; linarith only [Int.lt_floor_add_one X]
      · change X-(min ⌊X⌋ ((R:ℤ)-1):ℤ) ≤ (1:ℝ)
        rw [hh]; push_cast; norm_num [R] at hhi ⊢; linarith only [hhi]
    have hv := r.profile_refine k 4 120 (by decide) (by decide) (by decide) ⟨ht₀,ht₁⟩
      (by linarith only [hk₀]) (by linarith only [hk₁])
    rw [show ((4:ℤ):ℝ)*((k:ℝ)+t)/(4*(R:ℝ)) = X/R by norm_num; dsimp [t]; ring] at hv
    rw [hv,show X = (k:ℝ)+t by dsimp [t]; ring,knotSpline_cell _ _ ⟨ht₀,ht₁⟩]
  · rw [r.profile_vanish h]
    exact spline_nonneg (fun k => by positivity) _

end Favard.BalancedPositiveCert
