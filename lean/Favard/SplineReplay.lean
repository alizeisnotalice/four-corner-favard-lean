import Favard.SplineGrid
import Favard.SplineRowData

/-! Soundness of the exact packed integer replay for the template rows. -/
noncomputable section
open Set
namespace Favard.SplineRow

private def knots (r : SplineRow) : ℤ → ℤ := splineRowKnots r.n (fun k => (r.ordinate k:ℤ))

private theorem knots_even (r : SplineRow) (k : ℤ) : r.knots (-k) = r.knots k := by
  simp [knots,splineRowKnots]

private theorem sample_correct (r : SplineRow) (hv : r.ordinate r.n=0) (Y : ℤ) :
    (r.sample Y : ℤ) = splineSample48 r.knots Y := by
  have habs : splineSample48 r.knots Y = splineSample48 r.knots (Y.natAbs:ℤ) := by
    rcases le_total 0 Y with h|h
    · rw [Int.natCast_natAbs,abs_of_nonneg h]
    · rw [Int.natCast_natAbs,abs_of_nonpos h,splineSample48_even _ r.knots_even]
  rw [habs]
  let y := Y.natAbs
  have hd : (y:ℤ)/48 = ((y/48:ℕ):ℤ) := by omega
  have hm : (y:ℤ)%48 = ((y%48:ℕ):ℤ) := by omega
  have hz : y%48 ≤ 48 := by omega
  have hk (k : ℕ) : r.knots (k:ℤ) = if k<r.n then (r.ordinate k:ℤ) else 0 := by
    simp [knots,splineRowKnots]
  unfold sample splineSample48
  change ((if y ≥ 48*r.n then (0:ℕ) else (48-y%48)*r.ordinate (y/48)+(y%48)*r.ordinate (y/48+1):ℕ):ℤ) = (48-(y:ℤ)%48)*r.knots ((y:ℤ)/48)+
    (y:ℤ)%48*r.knots ((y:ℤ)/48+1)
  rw [hd,hm,show ((y/48:ℕ):ℤ)+1 = ((y/48+1:ℕ):ℤ) by push_cast; rfl,hk,hk]
  by_cases h : y ≥ 48*r.n
  · have h₀ : ¬ y/48 < r.n := by omega
    have h₁ : ¬ y/48+1 < r.n := by omega
    simp [h,h₀,h₁]
  · have h₀ : y/48 < r.n := by omega
    simp only [h,h₀, ↓reduceIte]
    by_cases h₁ : y/48+1 < r.n
    · simp only [h₁, ↓reduceIte]; push_cast [Nat.cast_sub hz]; rfl
    · have hn : y/48+1 = r.n := by omega
      simp only [h₁, ↓reduceIte]
      simp only [hn,hv,mul_zero,add_zero,Int.natCast_mul,Int.ofNat_sub hz]
      rfl

private theorem integerGap_explicit (r : SplineRow) (u x : ℤ) :
    splineIntegerGap r.n r.knots u x =
      let q := 4*x
      let a := 4*u
      let b := 144*(r.n:ℤ)-a
      let v := splineSample48 r.knots
      2*(4*v q + 2*(v (q+a)+v (q-a)+v (q+b)+v (q-b)) +
        v (q+a+b)+v (q-a-b)+v (q+a-b)+v (q-a+b))-7*v x := by
  simp [splineIntegerGap,Fin.sum_univ_succ,Favard.intMultiplicity,Favard.gridNormal,Favard.gridOffset]
  ring_nf

private theorem gapOK_sound (r : SplineRow) (hv : r.ordinate r.n=0) (u x : ℤ)
    (h : r.gapOK u x = true) : 0 ≤ splineIntegerGap r.n r.knots u x := by
  rw [integerGap_explicit]
  dsimp only
  simp_rw [← sample_correct r hv]
  apply sub_nonneg.mpr
  unfold gapOK at h
  exact_mod_cast of_decide_eq_true h

private theorem ray_sound (r : SplineRow) (u z : ℤ) {n : ℕ} (h : r.ray u z n=true) :
    ∀ k < n, r.gapOK u (z+12*(k:ℤ))=true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ray,Bool.and_eq_true] at h
    intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
    · exact ih h.2 k hl
    · exact h.1

private theorem hit_mem {u z c : ℤ} (h : -2 ≤ c ∧ c ≤ 2 ∧ (z+c*u)%12=0) :
    c ∈ ([(-2:ℤ),-1,0,1,2].filter fun d => (z+d*u)%12=0) := by
  apply List.mem_filter.mpr
  refine ⟨?_,by simpa using h.2.2⟩
  obtain ⟨h₁,h₂,_⟩ := h
  interval_cases c <;> decide

private theorem active_of_vertex (r : SplineRow) (u z : ℕ)
    (hv : splineIntVertex r.a r.b u z) : r.active u z=true := by
  unfold active
  apply decide_eq_true
  let L := [(-2:ℤ),-1,0,1,2].filter fun d => ((z:ℤ)+d*u)%12=0
  change (if _ then 1 else 2) ≤ L.length
  rcases hv with ⟨he,c,h⟩ | ⟨c,d,hcd,hc,hd⟩
  · have he' : u=r.a ∨ u=r.b := by exact_mod_cast he
    simp only [he', ↓reduceIte]
    exact List.length_pos_of_mem (hit_mem h)
  · have hsub : ({c,d}:Finset ℤ) ⊆ L.toFinset := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> exact List.mem_toFinset.mpr (hit_mem (by assumption))
    have hh := Finset.card_le_card hsub
    rw [Finset.card_pair hcd.ne] at hh
    have ht : 2 ≤ L.length := hh.trans (List.toFinset_card_le L)
    split_ifs <;> omega

private theorem slices_sound (r : SplineRow) (k : ℕ) (h : r.checkedSlices k) :
    ∀ j < k, r.slice (r.a+j) = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact ih h.1 j hj
    · exact h.2

private theorem int_vertex_mod (a b u x : ℤ) (h : splineIntVertex a b u x) :
    splineIntVertex a b u (x%12) := by
  simpa only [splineIntVertex,Int.emod_add_emod] using h

theorem checked_gap {r : SplineRow} (hc : r.Checked) {u x : ℤ}
    (h₁ : (r.a:ℤ) ≤ u) (h₂ : u ≤ r.b) (h₃ : 0 ≤ x) (h₄ : x ≤ 48*r.n)
    (hv : splineIntVertex r.a r.b u x) :
    0 ≤ splineIntegerGap r.n (splineRowKnots r.n (fun k => (r.ordinate k:ℤ))) u x := by
  obtain ⟨U,rfl⟩ : ∃ U : ℕ, u = (U:ℤ) := ⟨u.toNat,(Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨X,rfl⟩ : ∃ X : ℕ, x = (X:ℤ) := ⟨x.toNat,(Int.toNat_of_nonneg h₃).symm⟩
  have hU : r.a ≤ U ∧ U ≤ r.b := by exact_mod_cast And.intro h₁ h₂
  have hX : X ≤ 48*r.n := by exact_mod_cast h₄
  have hsl := slices_sound r _ hc.slices (U-r.a) (by omega)
  rw [Nat.add_sub_of_le hU.1] at hsl
  let z := X%12
  have hz : z < 12 := Nat.mod_lt _ (by decide)
  have ha : r.active U z=true := by
    apply active_of_vertex
    have hm := int_vertex_mod _ _ _ _ hv
    have he : (z:ℤ) = (X:ℤ)%12 := by dsimp [z]
    rw [he]; exact hm
  have hr := List.all_eq_true.mp hsl z (List.mem_range.mpr hz)
  simp only [ha,Bool.not_true,Bool.false_or] at hr
  have har : X = z+12*(X/12) := (Nat.mod_add_div _ _).symm
  have hb : X/12 < (48*r.n-z)/12+1 := by omega
  have hvalid := ray_sound _ _ _ hr (X/12) hb
  have hcast : (z:ℤ)+12*((X/12:ℕ):ℤ) = X := by exact_mod_cast har.symm
  rw [hcast] at hvalid
  have hend : r.ordinate r.n=0 := by
    have hh := hc.knots
    simp only [knotOK,Bool.and_eq_true] at hh
    simpa using hh.1
  exact gapOK_sound r hend _ _ hvalid

/-- The raw integer ordinates have units of one billion. -/
theorem checked_knots {r : SplineRow} (hc : r.Checked) (i : ℕ) (hi : i < r.n) :
    (500000000:ℝ)*(1-(i:ℝ)/r.n) ≤ (r.ordinate i:ℝ) ∧ (r.ordinate i:ℝ) ≤ 25000000000*(1-(i:ℝ)/r.n) := by
  have hh := hc.knots
  simp only [knotOK,Bool.and_eq_true] at hh
  have h := of_decide_eq_true (List.all_eq_true.mp hh.2 i (List.mem_range.mpr hi))
  have hn : 0 < (r.n:ℝ) := by exact_mod_cast hc.positiveSize
  have h₁ : ((r.n-i:ℕ):ℝ)*1000000000 ≤ 2*(r.n:ℝ)*r.ordinate i := by exact_mod_cast h.1
  have h₂ : (r.n:ℝ)*r.ordinate i ≤ 25*((r.n-i:ℕ):ℝ)*1000000000 := by exact_mod_cast h.2
  rw [Nat.cast_sub hi.le] at h₁ h₂
  constructor <;> field_simp <;> linarith only [h₁,h₂]

/-- Every checked row gives a uniform growth comparison at all real slopes
in its certified parameter interval. -/
theorem checked_growth {r : SplineRow} (hc : r.Checked) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    (ht : 12*r.n*normShift t ∈ Icc (r.a:ℝ) (r.b:ℝ)) (m l : ℕ) :
    (1/50:ℝ)*(7/8:ℝ)^l*energyIncrement m t ≤ energyIncrement (m+l) t := by
  let g := splineProfile r.n (fun k => (r.ordinate k:ℝ))
  have hbounds (x : ℝ) := splineProfile_tent_bounds hc.positiveSize _ (checked_knots hc) x
  have he (x : ℝ) : 7*g x ≤ 2*transfer (normShift t) g x := by
    apply splineProfile_transfer_certificate hc.positiveSize (fun k => (r.ordinate k:ℤ)) r.a r.b
      (c := 500000000) (C := 25000000000) (by norm_num)
    · intro k hk; simpa using checked_knots hc k hk
    · intro u x hu₁ hu₂ hx₁ hx₂ hvertex
      exact checked_gap hc hu₁ hu₂ hx₁ hx₂ hvertex
    · exact ht
  have hh := energyIncrement_growth_of_spline hl hu (by norm_num : (0:ℝ)<25000000000) g
    (fun x => (hbounds x).1) (fun x => (hbounds x).2) he m l
  norm_num at hh ⊢
  exact hh

end Favard.SplineRow
