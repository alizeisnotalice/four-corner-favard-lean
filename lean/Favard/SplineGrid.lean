import Favard.TentBound

/-! The exact piecewise-linear profiles used by the interval certificates.
The certificate coordinates are `X = 48*n*x` and `U = 12*n*u`. -/
noncomputable section
open Set
namespace Favard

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

/-- An integral refinement of the grid creates no new break in any open unit cell. -/
theorem knotSpline_refine (w : ℤ → ℝ) {D : ℤ} (hD : 0 < D) (k : ℤ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    knotSpline w (((k:ℝ)+t)/D) = (1-t)*knotSpline w ((k:ℝ)/D) +
      t*knotSpline w (((k:ℝ)+1)/D) := by
  let j := k/D
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hrem := Int.emod_nonneg k hD.ne'
  have hrem' := Int.emod_lt_of_pos k hD
  have hid := Int.emod_add_mul_ediv k D
  have h₁ : j*D ≤ k := by dsimp only [j]; linarith only [hid,hrem,mul_comm D (k/D)]
  have h₂ : k+1 ≤ (j+1)*D := by
    dsimp only [j]; rw [add_mul,one_mul]; linarith only [hid,hrem',mul_comm D (k/D)]
  have h₁' : (j:ℝ)*D ≤ k := by exact_mod_cast h₁
  have h₂' : (k:ℝ)+1 ≤ ((j:ℝ)+1)*D := by exact_mod_cast h₂
  have hcell (s : ℝ) (hs : s ∈ Icc 0 1) : ((k:ℝ)+s)/D ∈ Icc (j:ℝ) ((j:ℝ)+1) :=
    ⟨(le_div_iff₀ hD').mpr (by linarith [hs.1]), (div_le_iff₀ hD').mpr (by linarith [hs.2])⟩
  rw [knotSpline_cell_at w j (hcell t ht), knotSpline_cell_at w j (x := (k:ℝ)/D)
    (by simpa using hcell 0 (by norm_num)), knotSpline_cell_at w j (hcell 1 (by norm_num))]
  ring

/-- Every interior vertex coming from two distinct certificate normals has
integer coordinates; each normal difference is a divisor of twelve. -/
theorem spline_break_intersection {c d k j : ℤ} (hc : -2 ≤ c) (hd : d ≤ 2) (hcd : c < d)
    {X U : ℝ} (h₁ : X+c*U = 12*k) (h₂ : X+d*U = 12*j) :
    ∃ x u : ℤ, X = x ∧ U = u := by
  have he : ∃ h : ℤ, (d-c)*h=12 := by
    have hm : 1 ≤ d-c := by omega
    have hM : d-c ≤ 4 := by omega
    generalize hn : d-c = n at *
    interval_cases n
    · exact ⟨12,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨4,by decide⟩
    · exact ⟨3,by decide⟩
  obtain ⟨h, hh⟩ := he
  have hh' : ((d:ℝ)-c)*h=12 := by exact_mod_cast hh
  have hu : U = (h:ℝ)*(j-k) := by
    have hdiff : ((d:ℝ)-c)*U = 12*(j-k) := by linarith only [h₁,h₂]
    calc
      U = ((d:ℝ)-c)*h*U / 12 := by rw [hh']; ring
      _ = h*(((d:ℝ)-c)*U)/12 := by ring
      _ = _ := by rw [hdiff]; ring
  refine ⟨12*k-c*(h*(j-k)),h*(j-k),?_,?_⟩ <;> push_cast
  · rw [← hu]; linarith only [h₁]
  · exact hu

private theorem knotSpline_mono {w v : ℤ → ℝ} (h : ∀ k, w k ≤ v k) (x : ℝ) :
    knotSpline w x ≤ knotSpline v x := by
  let k := ⌊x⌋
  have hx : x ∈ Icc (k:ℝ) ((k:ℝ)+1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  simp only [knotSpline_cell_at _ k hx]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h _) (by linarith [hx.2])
  · exact mul_le_mul_of_nonneg_left (h _) (by linarith [hx.1])

private theorem knotSpline_mul (w : ℤ → ℝ) (c x : ℝ) :
    knotSpline (fun k => c*w k) x = c*knotSpline w x := by
  unfold knotSpline knotBlend
  ring

private theorem tentSpline_nonneg_side {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    knotSpline (fun k : ℤ => tent (k/n)) y = tent (y/n) := by
  let k := ⌊y⌋
  have hk : 0 ≤ k := Int.floor_nonneg.mpr hy
  have hk' : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : y ∈ Icc (k:ℝ) ((k:ℝ)+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  rw [knotSpline_cell_at _ k hh]
  have ht (x : ℝ) (hx : 0 ≤ x) : tent (x/n) = max (1-x/n) 0 := by
    rw [tent, abs_of_nonneg (div_nonneg hx hn'.le)]
  push_cast
  rw [ht _ hk', ht _ (by linarith), ht _ hy]
  by_cases hkn : k < (n:ℤ)
  · have hlast : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ (n:ℤ) by omega)
    have hmax (x : ℝ) (hx : x ≤ n) : max (1-x/n) 0 = 1-x/n :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hn').mpr hx))
    rw [hmax _ (by linarith),hmax _ hlast,hmax _ (by linarith [hh.2])]
    ring
  · have hfirst : (n:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hkn)
    have hmax (x : ℝ) (hx : (n:ℝ) ≤ x) : max (1-x/n) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((one_le_div hn').mpr hx))
    rw [hmax _ hfirst,hmax _ (by linarith),hmax _ (by linarith [hh.1])]
    ring

private theorem tentSpline {n : ℕ} (hn : 0 < n) (y : ℝ) :
    knotSpline (fun k : ℤ => tent (k/n)) y = tent (y/n) := by
  rcases le_total 0 y with hy|hy
  · exact tentSpline_nonneg_side hn hy
  have hs (k : ℤ) : tent ((-k:ℤ)/n) = tent (k/n) := by simp [tent, abs_div]
  rw [← knotSpline_even _ hs y, tentSpline_nonneg_side hn (neg_nonneg.mpr hy)]
  simp [tent, abs_div]

/-- The even compact template determined by `v 0,...,v (n-1)`.
The knot at `n` and all following knots have value zero. -/
def splineProfile (n : ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  knotSpline (fun k : ℤ => if k.natAbs < n then v k.natAbs else 0) (n*x)

theorem splineProfile_even (n : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    splineProfile n v (-x) = splineProfile n v x := by
  unfold splineProfile
  rw [mul_neg]
  exact knotSpline_even _ (fun k => by simp) _

/-- Exactly the comparison ratios certified at the finitely many nonzero knots. -/
theorem splineProfile_tent_bounds {n : ℕ} (hn : 0 < n) (v : ℕ → ℝ) {c C : ℝ}
    (hv : ∀ k < n, c*(1-(k:ℝ)/n) ≤ v k ∧ v k ≤ C*(1-(k:ℝ)/n)) (x : ℝ) :
    c*tent x ≤ splineProfile n v x ∧ splineProfile n v x ≤ C*tent x := by
  let w (k : ℤ) : ℝ := if k.natAbs < n then v k.natAbs else 0
  let p (k : ℤ) := tent ((k:ℝ)/n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb (k : ℤ) : c*p k ≤ w k ∧ w k ≤ C*p k := by
    have hp : p k = max (1-(k.natAbs:ℝ)/n) 0 := by
      simp [p, tent,abs_div,abs_of_nonneg hn'.le]
    simp only [hp, w]
    split_ifs with h
    · have hl : (k.natAbs:ℝ) ≤ n := by exact_mod_cast h.le
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one hn').mpr hl))]
      exact hv _ h
    · have hl : (n:ℝ) ≤ k.natAbs := by exact_mod_cast (le_of_not_gt h)
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hn').mpr hl))]; simp
  have hlow := knotSpline_mono (w := fun k => c*p k) (v := w) (fun k => (hb k).1) (n*x)
  have hhigh := knotSpline_mono (w := w) (v := fun k => C*p k) (fun k => (hb k).2) (n*x)
  have htent : knotSpline p (n*x) = tent x := by
    rw [show knotSpline p (n*x) = tent (n*x/n) from tentSpline hn _, mul_div_cancel_left₀ x hn'.ne']
  rw [knotSpline_mul, htent] at hlow hhigh
  exact ⟨hlow,hhigh⟩

@[fun_prop] theorem continuous_knotSpline (w : ℤ → ℝ) : Continuous (knotSpline w) := by
  have hc (k : ℤ) : ContinuousOn (knotSpline w) (Icc (k:ℝ) ((k:ℝ)+1)) := by
    exact (show Continuous (fun x : ℝ => (1-(x-k))*w k + (x-k)*w (k+1)) by fun_prop).continuousOn.congr
      (fun x hx => knotSpline_cell_at w k hx)
  rw [continuous_iff_continuousAt]
  intro x
  let k := ⌊x⌋
  have hleft := hc (k-1)
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel] at hleft
  have hjoin := hleft.union_of_isClosed (hc k) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith : (k:ℝ)-1 ≤ k) (by linarith : (k:ℝ) ≤ k+1)] at hjoin
  have hx₁ : (k:ℝ)-1 < x := by linarith [Int.floor_le x]
  have hx₂ : x < (k:ℝ)+1 := Int.lt_floor_add_one x
  exact (hjoin x ⟨hx₁.le,hx₂.le⟩).continuousAt (Icc_mem_nhds hx₁ hx₂)

theorem continuous_splineProfile (n : ℕ) (v : ℕ → ℝ) : Continuous (splineProfile n v) :=
  (continuous_knotSpline _).comp (continuous_const.mul continuous_id)

/-- Integer shifts in the replay's scaled coordinates, indexed by the two
three-point difference alphabets. -/
def gridNormal (i j : Fin 3) : ℤ := (i.val:ℤ)-j.val
def gridOffset (n : ℕ) (j : Fin 3) : ℤ := 36*n*((j.val:ℤ)-1)
private def digitMultiplicity (i : Fin 3) : ℝ := 2-|transferStep i|

/-- Twice the transfer minus seven times the original profile, in scaled
certificate coordinates. -/
def splineGridGap (n : ℕ) (w : ℤ → ℝ) (U X : ℝ) : ℝ :=
  2*∑ i : Fin 3, ∑ j : Fin 3, digitMultiplicity i * digitMultiplicity j *
    knotSpline w ((X + gridNormal i j*U + gridOffset n j)/12) - 7*knotSpline w (X/48)

/-- Equality with the original transfer on real-valued arguments. -/
theorem splineGridGap_eq_transfer (n : ℕ) (w : ℤ → ℝ) (u x : ℝ) :
    splineGridGap n w (12*n*u) (48*n*x) =
      2*transfer u (fun y => knotSpline w (n*y)) x - 7*knotSpline w (n*x) := by
  rw [transfer_eq_weighted]
  unfold splineGridGap
  rw [show (48*(n:ℝ)*x)/48 = n*x by ring]
  congr 2
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [digitMultiplicity]
  congr 2
  simp only [gridNormal, gridOffset, transferStep]
  push_cast
  ring

private theorem splineGridGap_x_cell (n : ℕ) (w : ℤ → ℝ) (U k : ℤ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    splineGridGap n w U (k+t) = (1-t)*splineGridGap n w U k + t*splineGridGap n w U ((k:ℝ)+1) := by
  have h (i j : Fin 3) :
      knotSpline w ((k+t + gridNormal i j*(U:ℝ) + gridOffset n j)/12) =
      (1-t)*knotSpline w (((k:ℝ) + gridNormal i j*(U:ℝ) + gridOffset n j)/12) +
      t*knotSpline w (((k:ℝ)+1 + gridNormal i j*(U:ℝ) + gridOffset n j)/12) := by
    have hh := knotSpline_refine w (D := 12) (by decide) (k+gridNormal i j*U+gridOffset n j) ht
    push_cast at hh
    convert hh using 2 <;> congr 1 <;> ring_nf
  unfold splineGridGap
  simp_rw [h]
  rw [show knotSpline w (((k:ℝ)+t)/48) = (1-t)*knotSpline w ((k:ℝ)/48) +
      t*knotSpline w (((k:ℝ)+1)/48) by exact knotSpline_refine w (D := 48) (by decide) k ht]
  have alg (a b c : ℝ) : a*((1-t)*b+t*c) = (1-t)*(a*b)+t*(a*c) := by ring
  simp only [alg, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- For fixed integral parameter `U`, the gap on an entire closed horizontal
segment is nonnegative if it is nonnegative at all integer points there. -/
theorem splineGridGap_at_integer_parameter (n : ℕ) (w : ℤ → ℝ) (U lo hi : ℤ)
    (h : ∀ k : ℤ, lo ≤ k → k ≤ hi → 0 ≤ splineGridGap n w U k)
    {X : ℝ} (hX : X ∈ Icc (lo:ℝ) (hi:ℝ)) : 0 ≤ splineGridGap n w U X := by
  by_cases hx : X=(hi:ℝ)
  · rw [hx]; exact h hi (by exact_mod_cast (show (lo:ℝ) ≤ hi by linarith [hX.1])) le_rfl
  let k := ⌊X⌋
  let t := X-(k:ℝ)
  have hk : lo ≤ k := Int.le_floor.mpr hX.1
  have hk' : k < hi := Int.floor_lt.mpr (lt_of_le_of_ne hX.2 hx)
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by dsimp only [t]; linarith [Int.lt_floor_add_one X]⟩
  rw [show X = (k:ℝ)+t by dsimp only [t]; ring, splineGridGap_x_cell _ _ _ _ ht]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (h k hk hk'.le))
    (mul_nonneg ht.1 (by simpa using h (k+1) (by omega) (by omega)))

open Filter Topology

/-- One of the five families of possible breaks in the scaled certificate. -/
def onSplineWall (U X : ℝ) (c : ℤ) : Prop :=
  -2 ≤ c ∧ c ≤ 2 ∧ ∃ k : ℤ, X + c*U = 12*k

/-- A replay vertex lies on a parameter endpoint and one break line,
or on two nonparallel break lines. -/
def splineVertex (a b U X : ℝ) : Prop :=
  ((U=a ∨ U=b) ∧ ∃ c, onSplineWall U X c) ∨
  ∃ c d, c < d ∧ onSplineWall U X c ∧ onSplineWall U X d

private theorem wall_vertex_integer (a b : ℤ) {U X : ℝ} (h : splineVertex a b U X) :
    ∃ x u : ℤ, X = x ∧ U = u := by
  rcases h with ⟨he,c,_,_,k,hk⟩ | ⟨c,d,hcd,hl,hd⟩
  · rcases he with rfl|rfl
    · refine ⟨12*k-c*a,a,?_,rfl⟩
      push_cast; linarith only [hk]
    · refine ⟨12*k-c*b,b,?_,rfl⟩
      push_cast; linarith only [hk]
  · obtain ⟨k,hk⟩ := hl.2.2
    obtain ⟨j,hj⟩ := hd.2.2
    exact spline_break_intersection hl.1 hd.2.1 hcd hk hj

private theorem small_segment_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) (d : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, x+h*d ∈ Ioo a b ∧ x-h*d ∈ Ioo a b := by
  have hp : Continuous (fun h : ℝ => x+h*d) := by fun_prop
  have hm : Continuous (fun h : ℝ => x-h*d) := by fun_prop
  have h₁ := hp.continuousAt (x := 0) (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
  have h₂ := hm.continuousAt (x := 0) (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))
  exact Filter.Eventually.and h₁ h₂

private theorem small_segment_Icc {a b x d : ℝ} (hx : x ∈ Icc a b)
    (hc : x=a ∨ x=b → d=0) :
    ∀ᶠ h : ℝ in 𝓝 0, x+h*d ∈ Icc a b ∧ x-h*d ∈ Icc a b := by
  by_cases he : x=a ∨ x=b
  · rw [hc he]; exact Eventually.of_forall (by simpa using And.intro hx hx)
  have ho : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (fun h => he (Or.inl h.symm)),
    lt_of_le_of_ne hx.2 (fun h => he (Or.inr h))⟩
  filter_upwards [small_segment_Ioo ho d] with h hh
  exact ⟨Ioo_subset_Icc_self hh.1, Ioo_subset_Icc_self hh.2⟩

private theorem knotSpline_midpoint_local (w : ℤ → ℝ) (y e : ℝ)
    (h : ∀ k : ℤ, y = k → e=0) :
    ∀ᶠ s : ℝ in 𝓝 0, knotSpline w (y+s*e) + knotSpline w (y-s*e) = 2*knotSpline w y := by
  let k := ⌊y⌋
  have hy : y ∈ Icc (k:ℝ) ((k:ℝ)+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hh : y = k ∨ y = (k:ℝ)+1 → e=0 := by
    rintro (h₁|h₂)
    · exact h k h₁
    · exact h (k+1) (by simpa using h₂)
  filter_upwards [small_segment_Icc hy hh] with s hs
  rw [knotSpline_cell_at w k hs.1, knotSpline_cell_at w k hs.2, knotSpline_cell_at w k hy]
  ring

private theorem splineGridGap_midpoint_local (n : ℕ) (w : ℤ → ℝ) (U X du dx : ℝ)
    (hwall : ∀ c : ℤ, onSplineWall U X c → dx+c*du=0) :
    ∀ᶠ s : ℝ in 𝓝 0, splineGridGap n w (U+s*du) (X+s*dx) +
      splineGridGap n w (U-s*du) (X-s*dx) = 2*splineGridGap n w U X := by
  let A (i j : Fin 3) (u x : ℝ) := (x+gridNormal i j*u+gridOffset n j)/12
  have hcomp (i j : Fin 3) : ∀ᶠ s : ℝ in 𝓝 0,
      knotSpline w (A i j (U+s*du) (X+s*dx)) + knotSpline w (A i j (U-s*du) (X-s*dx)) =
        2*knotSpline w (A i j U X) := by
    let c := gridNormal i j
    have hnorm : -2 ≤ c ∧ c ≤ 2 := by dsimp [c,gridNormal]; omega
    have hh := knotSpline_midpoint_local w (A i j U X) ((dx+c*du)/12) (by
      intro k hk
      have ho : onSplineWall U X c := ⟨hnorm.1,hnorm.2, k-3*n*((j.val:ℤ)-1), by
        dsimp only [A,gridOffset] at hk
        push_cast at hk ⊢
        dsimp only [c]; linarith only [hk]⟩
      rw [hwall c ho,zero_div])
    filter_upwards [hh] with s hs
    convert hs using 2 <;> congr 1 <;> dsimp only [A,c] <;> ring
  have hbase := knotSpline_midpoint_local w (X/48) (dx/48) (by
    intro k hk
    have hw : onSplineWall U X 0 := ⟨by decide,by decide,4*k,by push_cast; linarith only [hk]⟩
    have hd : dx=0 := by simpa using hwall 0 hw
    rw [hd,zero_div])
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hcomp i))
  filter_upwards [hbase,hall] with s hb hs
  have hsum := congrArg (fun f : Fin 3 → Fin 3 → ℝ => ∑ i, ∑ j, digitMultiplicity i*digitMultiplicity j*f i j)
    (funext (fun i => funext (hs i)))
  simp only [mul_add, Finset.sum_add_distrib,
    show ∀ d f : ℝ, d*(2*f) = 2*(d*f) by intros; ring, ← Finset.mul_sum] at hsum
  change 2*_ - 7*knotSpline w ((X+s*dx)/48) + (2*_ - 7*knotSpline w ((X-s*dx)/48)) =
    2*(2*_ - 7*knotSpline w (X/48))
  rw [show (X+s*dx)/48 = X/48+s*(dx/48) by ring, show (X-s*dx)/48 = X/48-s*(dx/48) by ring]
  dsimp only [A] at hsum
  linarith only [hb,hsum]

private theorem admissible_direction (n : ℕ) {a b U X : ℝ} (hv : ¬ splineVertex a b U X) :
    ∃ du dx : ℝ, (du ≠ 0 ∨ dx ≠ 0) ∧ (U=a ∨ U=b → du=0) ∧
      (X=0 ∨ X=48*n → dx=0) ∧ (∀ c, onSplineWall U X c → dx+c*du=0) := by
  have hxwall (h : X=0 ∨ X=48*n) : onSplineWall U X 0 := by
    refine ⟨by decide,by decide,?_⟩
    rcases h with rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨4*n, by push_cast; ring⟩
  by_cases he : U=a ∨ U=b
  · have hnone (c : ℤ) (h : onSplineWall U X c) : False := hv (Or.inl ⟨he,c,h⟩)
    exact ⟨0,1,Or.inr one_ne_zero,fun _ => rfl,fun hx => (hnone _ (hxwall hx)).elim,
      fun c hw => (hnone c hw).elim⟩
  by_cases hex : ∃ c, onSplineWall U X c
  · obtain ⟨c,hc⟩ := hex
    have hu (d : ℤ) (hd : onSplineWall U X d) : d=c := by
      rcases lt_trichotomy d c with h|h|h
      · exact (hv (Or.inr ⟨d,c,h,hd,hc⟩)).elim
      · exact h
      · exact (hv (Or.inr ⟨c,d,h,hc,hd⟩)).elim
    refine ⟨1,-(c:ℝ),Or.inl one_ne_zero,fun h => (he h).elim,?_,?_⟩
    · intro hx; rw [← hu 0 (hxwall hx)]; norm_num
    · intro d hd; rw [hu d hd]; ring
  · exact ⟨1,0,Or.inl one_ne_zero,fun h => (he h).elim,fun _ => rfl,fun c h => (hex ⟨c,h⟩).elim⟩

set_option maxHeartbeats 1800000 in
/-- The sparse replay criterion on the full real parameter rectangle. On an
end wall it suffices to test one normal; in the interior two distinct normals
are required. All tested arguments are integer grid coordinates. -/
theorem splineGridGap_of_vertices (n : ℕ) (w : ℤ → ℝ) (a b : ℤ)
    (check : ∀ u x : ℤ, a ≤ u → u ≤ b → 0 ≤ x → x ≤ 48*n →
      splineVertex a b u x → 0 ≤ splineGridGap n w u x)
    {U X : ℝ} (hU : U ∈ Icc (a:ℝ) (b:ℝ)) (hX : X ∈ Icc 0 (48*(n:ℝ))) :
    0 ≤ splineGridGap n w U X := by
  let S : Set (ℝ × ℝ) := Icc (a:ℝ) (b:ℝ) ×ˢ Icc 0 (48*(n:ℝ))
  let F (p : ℝ × ℝ) := splineGridGap n w p.1 p.2
  let Q (p : ℝ × ℝ) := p.1^2+p.2^2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF : Continuous F := by
    unfold F splineGridGap
    fun_prop (disch := exact continuous_knotSpline _)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hin : (U,X) ∈ S := ⟨hU,hX⟩
  obtain ⟨p,hp,hpmin⟩ := hS.exists_isMinOn ⟨_,hin⟩ hF.continuousOn
  let M := S ∩ {q | F q = F p}
  have hM : IsCompact M := hS.inter_right (isClosed_eq hF continuous_const)
  have hpM : p ∈ M := ⟨hp,rfl⟩
  obtain ⟨q,hq,hqmax⟩ := hM.exists_isMaxOn ⟨p,hpM⟩ hQ.continuousOn
  have hv : splineVertex a b q.1 q.2 := by
    by_contra hnot
    obtain ⟨du,dx,hne,hu,hx,hwall⟩ := admissible_direction n hnot
    have hseg := splineGridGap_midpoint_local n w q.1 q.2 du dx hwall
    have hu' := small_segment_Icc hq.1.1 hu
    have hx' := small_segment_Icc hq.1.2 hx
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp ((hseg.and hu').and hx')
    let s := ε/2
    have hs : 0 < s := by dsimp [s]; linarith
    have hsmall : dist s 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; dsimp [s]; linarith
    obtain ⟨⟨hmid,hU'⟩,hX'⟩ := hh hsmall
    let v : ℝ × ℝ := (q.1+s*du,q.2+s*dx)
    let v' : ℝ × ℝ := (q.1-s*du,q.2-s*dx)
    have hvS : v ∈ S := ⟨hU'.1,hX'.1⟩
    have hv'S : v' ∈ S := ⟨hU'.2,hX'.2⟩
    change F v + F v' = 2*F q at hmid
    have hqF : F q = F p := hq.2
    have hmin₁ : F p ≤ F v := hpmin hvS
    have hmin₂ : F p ≤ F v' := hpmin hv'S
    have hvF : F v = F p := by linarith only [hmin₁,hmin₂,hmid,hqF]
    have hv'F : F v' = F p := by linarith only [hmin₁,hmin₂,hmid,hqF]
    have hmax₁ : Q v ≤ Q q := hqmax (show v ∈ M from ⟨hvS,hvF⟩)
    have hmax₂ : Q v' ≤ Q q := hqmax (show v' ∈ M from ⟨hv'S,hv'F⟩)
    have hpos : 0 < (s*du)^2 + (s*dx)^2 := by
      rcases hne with hd|hd
      · positivity [sq_pos_of_ne_zero (mul_ne_zero hs.ne' hd)]
      · positivity [sq_pos_of_ne_zero (mul_ne_zero hs.ne' hd)]
    dsimp only [Q,v,v'] at hmax₁ hmax₂
    nlinarith only [hmax₁,hmax₂,hpos]
  obtain ⟨x,u,heX,heU⟩ := wall_vertex_integer a b hv
  have h₁ := hq.1.1
  have h₂ := hq.1.2
  change q.1 ∈ Icc (a:ℝ) b at h₁
  change q.2 ∈ Icc (0:ℝ) (48*(n:ℝ)) at h₂
  rw [heU] at h₁; rw [heX] at h₂; rw [heU,heX] at hv
  have hcheck := check u x (by exact_mod_cast h₁.1) (by exact_mod_cast h₁.2)
    (by exact_mod_cast h₂.1) (by exact_mod_cast h₂.2) hv
  have hq0 : 0 ≤ F q := by dsimp only [F]; rwa [heU,heX]
  have hval : F q = F p := hq.2
  have hlast : F p ≤ F (U,X) := hpmin hin
  change 0 ≤ F (U,X)
  exact hq0.trans (hval.trans_le hlast)

/-- The integer wall test in the replay is the divisibility condition
`12 ∣ x+c*u` for one of the five integer normals. -/
theorem onSplineWall_int_iff (u x c : ℤ) :
    onSplineWall u x c ↔ -2 ≤ c ∧ c ≤ 2 ∧ (x+c*u)%12=0 := by
  unfold onSplineWall
  rw [← Int.dvd_iff_emod_eq_zero]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨k,?_⟩ <;> exact_mod_cast hk

/-- Integer numerator for the value at an integral `Y` on the 48-fold
refinement. The signed Euclidean quotient makes this formula work on both sides. -/
def splineSample48 (w : ℤ → ℤ) (Y : ℤ) : ℤ :=
  (48-Y%48)*w (Y/48)+(Y%48)*w (Y/48+1)

theorem splineSample48_correct (w : ℤ → ℤ) (Y : ℤ) :
    (splineSample48 w Y : ℝ) = 48*knotSpline (fun k => (w k:ℝ)) (Y/48) := by
  have hm : 0 ≤ Y%48 := Int.emod_nonneg _ (by decide)
  have hM : Y%48 < 48 := Int.emod_lt_of_pos _ (by decide)
  have h₁ : 0 ≤ ((Y%48:ℤ):ℝ) := by exact_mod_cast hm
  have h₂ : ((Y%48:ℤ):ℝ) < 48 := by exact_mod_cast hM
  have hid : ((Y%48:ℤ):ℝ)+48*((Y/48:ℤ):ℝ)=Y := by exact_mod_cast Int.emod_add_mul_ediv Y 48
  have he : (Y:ℝ)/48 = ((Y/48:ℤ):ℝ)+((Y%48:ℤ):ℝ)/48 := by linarith only [hid]
  rw [he,knotSpline_cell _ _ (t := ((Y%48:ℤ):ℝ)/48) ⟨by positivity,by linarith⟩]
  simp only [splineSample48,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  ring

def intMultiplicity (i : Fin 3) : ℤ := 2-|((i.val:ℤ)-1)|

/-- The exact integer gap at a scaled grid point. -/
def splineIntegerGap (n : ℕ) (w : ℤ → ℤ) (u x : ℤ) : ℤ :=
  2*∑ i : Fin 3, ∑ j : Fin 3, intMultiplicity i * intMultiplicity j *
    splineSample48 w (4*(x+gridNormal i j*u+gridOffset n j)) - 7*splineSample48 w x

theorem splineIntegerGap_correct (n : ℕ) (w : ℤ → ℤ) (u x : ℤ) :
    (splineIntegerGap n w u x : ℝ) = 48*splineGridGap n (fun k => (w k:ℝ)) u x := by
  have hmult (i : Fin 3) : (intMultiplicity i : ℝ) = digitMultiplicity i := by
    simp [intMultiplicity, digitMultiplicity, transferStep]
  have hshift (y : ℤ) : (splineSample48 w (4*y):ℝ) = 48*knotSpline (fun k => (w k:ℝ)) (y/12) := by
    rw [splineSample48_correct]; push_cast; congr 2; ring
  unfold splineIntegerGap splineGridGap
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat, Int.cast_sum, hmult,hshift]
  rw [splineSample48_correct]
  simp only [show ∀ a b : ℝ, a*(48*b) = 48*(a*b) by intros; ring, ← Finset.mul_sum]
  ring

/-- Finite congruence filter with integer data, prior to any use of real arithmetic. -/
def splineIntVertex (a b u x : ℤ) : Prop :=
  ((u=a ∨ u=b) ∧ ∃ c : ℤ, -2 ≤ c ∧ c ≤ 2 ∧ (x+c*u)%12=0) ∨
  ∃ c d : ℤ, c<d ∧ (-2 ≤ c ∧ c ≤ 2 ∧ (x+c*u)%12=0) ∧
    (-2 ≤ d ∧ d ≤ 2 ∧ (x+d*u)%12=0)

theorem splineVertex_iff_int (a b u x : ℤ) :
    splineVertex a b u x ↔ splineIntVertex a b u x := by
  simp only [splineVertex, splineIntVertex, Int.cast_inj, onSplineWall_int_iff]

/-- Finite integer gap checks imply the real transfer inequality throughout
the certificate rectangle in the original coordinates. -/
theorem transfer_of_splineIntegerGap (n : ℕ) (w : ℤ → ℤ) (a b : ℤ)
    (check : ∀ u x : ℤ, a ≤ u → u ≤ b → 0 ≤ x → x ≤ 48*n →
      splineIntVertex a b u x → 0 ≤ splineIntegerGap n w u x)
    {u x : ℝ} (hu : 12*n*u ∈ Icc (a:ℝ) (b:ℝ)) (hx : x ∈ Icc (0:ℝ) 1) :
    7*knotSpline (fun k => (w k:ℝ)) (n*x) ≤
      2*transfer u (fun y => knotSpline (fun k => (w k:ℝ)) (n*y)) x := by
  have h := splineGridGap_of_vertices n (fun k => (w k:ℝ)) a b (fun U X hu₁ hu₂ hx₁ hx₂ hv => by
    have h₁ := check U X hu₁ hu₂ hx₁ hx₂ ((splineVertex_iff_int _ _ _ _).mp hv)
    have h₂ : 0 ≤ (splineIntegerGap n w U X : ℝ) := by exact_mod_cast h₁
    rw [splineIntegerGap_correct] at h₂
    linarith only [h₂]) hu (X := 48*n*x) ⟨mul_nonneg (by positivity) hx.1,
      mul_le_of_le_one_right (by positivity) hx.2⟩
  rw [splineGridGap_eq_transfer] at h
  linarith only [h]

/-- Raw integral knot data reflected across zero and set to zero from `n` onwards. -/
def splineRowKnots (n : ℕ) (v : ℕ → ℤ) (k : ℤ) : ℤ :=
  if k.natAbs < n then v k.natAbs else 0

theorem splineSample48_even (w : ℤ → ℤ) (he : ∀ k, w (-k) = w k) (Y : ℤ) :
    splineSample48 w (-Y) = splineSample48 w Y := by
  apply Int.cast_injective (α := ℝ)
  rw [splineSample48_correct,splineSample48_correct, Int.cast_neg, neg_div,
    knotSpline_even _ (fun k => by rw [he k])]

private theorem transfer_even_of_even (g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x) (u x : ℝ) :
    transfer u g (-x) = transfer u g x := by
  unfold transfer
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [← hg (4*x+transferDigit u i-transferDigit u j)]
  congr 1; ring

/-- Finite integer row data give the true all-real transfer inequality on
the whole closed parameter interval. The knot values use the raw integer
units, so both sides of the transfer comparison have the same scale. -/
theorem splineProfile_transfer_certificate {n : ℕ} (hn : 0 < n) (v : ℕ → ℤ) (a b : ℤ)
    {c C : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i < n, c*(1-(i:ℝ)/n) ≤ v i ∧ (v i:ℝ) ≤ C*(1-(i:ℝ)/n))
    (check : ∀ u x : ℤ, a ≤ u → u ≤ b → 0 ≤ x → x ≤ 48*n →
      splineIntVertex a b u x → 0 ≤ splineIntegerGap n (splineRowKnots n v) u x)
    {u : ℝ} (hu : 12*n*u ∈ Icc (a:ℝ) (b:ℝ)) (x : ℝ) :
    7*splineProfile n (fun i => (v i:ℝ)) x ≤ 2*transfer u (splineProfile n (fun i => (v i:ℝ))) x := by
  let g := splineProfile n (fun i => (v i:ℝ))
  have hcomp (y : ℝ) := splineProfile_tent_bounds hn (fun i => (v i:ℝ)) hv y
  have hg (y : ℝ) : 0 ≤ g y := (mul_nonneg hc (le_max_right _ _)).trans (hcomp y).1
  have he (y : ℝ) : g (-y) = g y := splineProfile_even _ _ _
  suffices hs : ∀ y : ℝ, 0 ≤ y → 7*g y ≤ 2*transfer u g y by
    rcases le_total 0 x with hx|hx
    · exact hs x hx
    · simpa only [he,transfer_even_of_even g he] using hs (-x) (neg_nonneg.mpr hx)
  intro y hy
  by_cases hy' : y ≤ 1
  · have h := transfer_of_splineIntegerGap _ _ _ _ check hu ⟨hy,hy'⟩
    have hid : (fun x : ℝ => knotSpline (fun k => (splineRowKnots n v k:ℝ)) (n*x)) = g := by
      funext x
      unfold g splineProfile
      congr 1
      funext k
      by_cases hkn : k.natAbs < n <;> simp [splineRowKnots,hkn]
    change 7*((fun x : ℝ => knotSpline (fun k => (splineRowKnots n v k:ℝ)) (n*x)) y) ≤
      2*transfer u (fun x : ℝ => knotSpline (fun k => (splineRowKnots n v k:ℝ)) (n*x)) y at h
    rwa [hid] at h
  · have ht : tent y = 0 := max_eq_right (by rw [abs_of_nonneg hy]; linarith)
    have hz : g y = 0 := le_antisymm (by simpa only [ht,mul_zero] using (hcomp y).2) (hg y)
    rw [hz,mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hg _))

private theorem iterate_transfer_scalar (u : ℝ) (n : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    (transfer u)^[n] (fun x => c*g x) = fun x => c*((transfer u)^[n] g x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact funext (transfer_const_mul u c _)

/-- A template lower eigen-inequality with tent comparison implies (4) in the
source normalization, uniformly in the starting depth and suffix length. -/
theorem energyIncrement_growth_of_spline {t c C : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (hC : 0 < C) (g : ℝ → ℝ) (hlo : ∀ x, c*tent x ≤ g x) (hhi : ∀ x, g x ≤ C*tent x)
    (he : ∀ x, 7*g x ≤ 2*transfer (normShift t) g x) (m l : ℕ) :
    (c/C)*(7/8:ℝ)^l*energyIncrement m t ≤ energyIncrement (m+l) t := by
  let T := transfer (normShift t)
  have hmono : Monotone T := transfer_monotone _
  have hg : ∀ n x, (7/2:ℝ)^n*g x ≤ T^[n] g x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      have h₁ := hmono (show (fun y => (7/2:ℝ)^n*g y) ≤ T^[n] g from ih) x
      change transfer _ (fun y => (7/2:ℝ)^n*g y) x ≤ T (T^[n] g) x at h₁
      rw [transfer_const_mul] at h₁
      rw [Function.iterate_succ_apply',pow_succ]
      have h₂ : (7/2:ℝ)*g x ≤ transfer (normShift t) g x := by linarith only [he x]
      have hp := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (7/2:ℝ)^n)
      linarith only [hp,h₁]
  have hstep (x : ℝ) : ((7/2:ℝ)^l*c/C)*tent x ≤ T^[l] tent x := by
    have h₁ := (hmono.iterate l) (show g ≤ fun y => C*tent y from hhi) x
    change T^[l] g x ≤ ((transfer (normShift t))^[l] (fun y => C*tent y)) x at h₁
    rw [iterate_transfer_scalar] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hlo x) (by positivity : 0 ≤ (7/2:ℝ)^l)
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith only [hg l x,h₁,h₂]
  let x := 3-normShift t-normShift t
  have h := hmono.iterate m (show (fun y => ((7/2:ℝ)^l*c/C)*tent y) ≤ T^[l] tent from hstep) x
  change ((transfer (normShift t))^[m] (fun y => ((7/2:ℝ)^l*c/C)*tent y)) x ≤ T^[m] (T^[l] tent) x at h
  rw [iterate_transfer_scalar] at h
  rw [energyIncrement_eq_transfer _ hl hu,energyIncrement_eq_transfer _ hl hu]
  change _ ≤ (1/4:ℝ)^(m+l+1)*T^[m+l] tent x
  rw [Function.iterate_add_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/4:ℝ)^(m+l+1)))
  apply le_of_eq
  change _ = _*(((7/2:ℝ)^l*c/C)*T^[m] tent x)
  rw [show m+l+1 = m+1+l by omega,pow_add]
  rw [show (7/8:ℝ)^l = (1/4:ℝ)^l*(7/2:ℝ)^l by rw [← mul_pow]; norm_num]
  ring

end Favard
