import Favard.BalancedPositiveCertCore
import Favard.BalancedPositiveCertSpline

/-! Soundness of the finite tests for the actual continuous opposing transfer. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Favard.BalancedPositiveCert

def transfer (p s : Digit → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := 4 * ∑ d, p d * g (4*x+s d)

def Witness.stepWeight (r : Witness) (x : ℝ) : ℝ := r.weight ⌊(R:ℝ)*x⌋

def StepBounds (s : Digit → ℝ) : Prop := ∀ d, (R:ℝ)*s d ∈ Icc (lower d:ℝ) (upper d:ℝ)

def ProbabilityBounds (b : ProbBounds) (p : Digit → ℝ) : Prop :=
  ∀ d, 0 ≤ p d ∧ p d ≤ (b.at d:ℝ)/unit

private theorem sum9_real (v : Digit → ℕ) : (sum9 v:ℝ) = ∑ d, (v d:ℝ) := by
  have h₁ : (0:Fin 2).succ = (1:Fin 3) := by decide
  have h₂ : (0:Fin 1).succ.succ = (2:Fin 3) := by decide
  simp only [sum9,Nat.cast_add,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h₁,h₂]
  ring

/-- Integer-shift extrema at the two vertices control the entire unit edge. -/
private theorem slide_upper (w : ℤ → ℝ) (e l h : ℤ) {a b t s : ℝ}
    (ht : t ∈ Ico 0 1) (hs : s ∈ Icc (l:ℝ) (h:ℝ))
    (ha : ∀ j : ℤ, l ≤ j → j ≤ h → w (e+j) ≤ a)
    (hb : ∀ j : ℤ, l ≤ j → j ≤ h → w (e+1+j) ≤ b) :
    knotSpline w ((e:ℝ)+t+s) ≤ (1-t)*a+t*b := by
  let j := ⌊t+s⌋
  let v := t+s-j
  have hj : (j:ℝ) ≤ t+s := Int.floor_le _
  have hj' : t+s < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hv : v ∈ Icc 0 1 := ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
  have hjl : l ≤ j := Int.le_floor.mpr (by linarith [hs.1,ht.1])
  have hjh : j ≤ h := by
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith [hs.2,ht.2]
  rw [show (e:ℝ)+t+s = ((e+j:ℤ):ℝ)+v by dsimp only [v]; push_cast; ring, knotSpline_cell w _ hv]
  have ha₀ := ha j hjl hjh
  have hb₁ : w (e+j+1) ≤ b := by simpa only [add_right_comm e j 1] using hb j hjl hjh
  by_cases hL : j=l
  · have hvt : t ≤ v := by dsimp only [v]; rw [hL]; linarith [hs.1]
    by_cases hH : j=h
    · have heq : v=t := by
        have h₀ : (j:ℝ)=l := by rw [hL]
        have h₁ : (j:ℝ)=h := by rw [hH]
        dsimp only [v]; linarith [hs.1,hs.2]
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_left ha₀ (sub_nonneg.mpr ht.2.le))
        (mul_le_mul_of_nonneg_left hb₁ ht.1)
    have ha₁ : w (e+j+1) ≤ a := by simpa only [add_assoc] using ha (j+1) (by omega) (by omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr ha₀),
      mul_nonneg (sub_nonneg.mpr hvt) (sub_nonneg.mpr ha₁),mul_nonneg ht.1 (sub_nonneg.mpr hb₁)]
  have hb₀ : w (e+j) ≤ b := by
    simpa only [show e+1+(j-1)=e+j by ring] using hb (j-1) (by omega) (by omega)
  by_cases hH : j=h
  · have hvt : v ≤ t := by dsimp only [v]; rw [hH]; linarith [hs.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha₀),
      mul_nonneg (sub_nonneg.mpr hvt) (sub_nonneg.mpr hb₀),mul_nonneg hv.1 (sub_nonneg.mpr hb₁)]
  have ha₁ : w (e+j+1) ≤ a := by simpa only [add_assoc] using ha (j+1) (by omega) (by omega)
  have hA := add_le_add (mul_le_mul_of_nonneg_left ha₀ (sub_nonneg.mpr hv.2))
    (mul_le_mul_of_nonneg_left ha₁ hv.1)
  have hB := add_le_add (mul_le_mul_of_nonneg_left hb₀ (sub_nonneg.mpr hv.2))
    (mul_le_mul_of_nonneg_left hb₁ hv.1)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (show (1-v)*w (e+j)+v*w (e+j+1) ≤ a by linarith only [hA])),
    mul_nonneg ht.1 (sub_nonneg.mpr (show (1-v)*w (e+j)+v*w (e+j+1) ≤ b by linarith only [hB]))]

private theorem posFloorRange {c : ℤ} {x : ℝ} (h : x ∈ Ioo (-(c:ℝ)) (c:ℝ)) :
    -c ≤ ⌊x⌋ ∧ ⌊x⌋ < c := by
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact h.1.le
  · exact Int.floor_lt.mpr h.2

/-- The test's ratio is an upper envelope on the actual continuous spatial edge. -/
theorem Checks.transfer_le {r : Witness} (h : Checks r) {p s : Digit → ℝ}
    (hp : ProbabilityBounds r.env.p p) (hs : StepBounds s) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    let e := ⌊4*(R:ℝ)*x⌋
    transfer p s r.env.profile x ≤ (r.env.ratio e:ℝ)/unit * r.env.profile x := by
  intro e
  let t := 4*(R:ℝ)*x-(e:ℝ)
  have hfloor : e = ⌊4*(R:ℝ)*x⌋ := rfl
  have hR : 0 < (R:ℝ) := by positivity
  have ht : t∈Ico 0 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by
    change 4*(R:ℝ)*x-(e:ℝ) < 1
    rw [hfloor]
    linarith only [Int.lt_floor_add_one (4*(R:ℝ)*x)]⟩
  have he : -4*(R:ℤ) ≤ e ∧ e < 4*(R:ℤ) := by
    apply posFloorRange (c := 4*(R:ℤ))
    push_cast
    exact ⟨by nlinarith only [mul_pos hR (sub_pos.mpr hx.1)],
      by nlinarith only [mul_pos hR (sub_pos.mpr hx.2)]⟩
  have hv := h.signedRatio he.1 he.2
  have hden := r.env.profile_refine e 1 480 (by decide) (by decide) (by decide) ⟨ht.1,ht.2.le⟩
    (by simpa using he.1) (by simpa using (show e+1 ≤ 4*(R:ℤ) by omega))
  have hxEq : ((1:ℤ):ℝ)*((e:ℝ)+t)/(4*(R:ℝ)) = x := by norm_num [R]; dsimp only [t]; ring
  rw [hxEq,one_mul,one_mul] at hden
  let A (k : ℤ) (d : Digit) := maxAt (fun v => r.env.knot (4*v)) (k+lower d) (upper d-lower d).toNat
  have hnum (d : Digit) : r.env.profile (4*x+s d) ≤ (1-t)*(A e d:ℝ)+t*(A (e+1) d:ℝ) := by
    have hX : 4*x+s d = ((e:ℝ)+t+(R:ℝ)*s d)/R := by dsimp only [t]; norm_num [R]; ring
    rw [hX]
    refine (r.env.profile_le_shiftSpline _).trans (slide_upper _ e (lower d) (upper d) ht (hs d) ?_ ?_)
    · intro j hj₀ hj₁
      have hh := interval_le_maxAt (fun v => r.env.knot (4*v))
        (a := e+lower d) (b := e+upper d) (j := e+j) (by omega) (by omega)
      have hh' : r.env.knot (4*(e+j)) ≤ A e d := by
        simpa only [A,show e+upper d-(e+lower d)=upper d-lower d by ring] using hh
      exact_mod_cast hh'
    · intro j hj₀ hj₁
      have hh := interval_le_maxAt (fun v => r.env.knot (4*v))
        (a := e+1+lower d) (b := e+1+upper d) (j := e+1+j) (by omega) (by omega)
      have hh' : r.env.knot (4*(e+1+j)) ≤ A (e+1) d := by
        simpa only [A,show e+1+upper d-(e+1+lower d)=upper d-lower d by ring] using hh
      exact_mod_cast hh'
  have sumV (k : ℤ) : 4*(∑ d, (r.env.p.at d:ℝ)*(A k d:ℝ)) = (r.env.vertexSum k:ℝ) := by
    simp only [Envelope.vertexSum, Nat.cast_mul,Nat.cast_ofNat,sum9_real,A]
  have hterms (d : Digit) : unit*(p d*r.env.profile (4*x+s d)) ≤
      (1-t)*((r.env.p.at d:ℝ)*(A e d:ℝ))+t*((r.env.p.at d:ℝ)*(A (e+1) d:ℝ)) := by
    have hp' : (unit:ℝ)*p d ≤ r.env.p.at d := by
      simpa only [mul_comm (unit:ℝ)] using (le_div_iff₀ (by positivity : 0 < (unit:ℝ))).mp (hp d).2
    calc
      _ = ((unit:ℝ)*p d)*r.env.profile (4*x+s d) := by ring
      _ ≤ (r.env.p.at d:ℝ)*(r.env.profile (4*x+s d)) :=
        mul_le_mul_of_nonneg_right hp' (r.env.profile_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hnum d) (by positivity)).trans_eq (by ring)
  have hsum : (unit:ℝ)*transfer p s r.env.profile x ≤
      (1-t)*(r.env.vertexSum e:ℝ)+t*(r.env.vertexSum (e+1):ℝ) := by
    unfold transfer
    calc
      _ = 4*∑ d, (unit:ℝ)*(p d*r.env.profile (4*x+s d)) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4*∑ d, ((1-t)*((r.env.p.at d:ℝ)*(A e d:ℝ))+t*((r.env.p.at d:ℝ)*(A (e+1) d:ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hterms d) (by norm_num)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← sumV e,← sumV (e+1)]; ring
  have he₀ : (r.env.vertexSum e:ℝ) ≤ (r.env.ratio e:ℝ)*(r.env.knot e:ℝ) := by exact_mod_cast hv.1
  have he₁ : (r.env.vertexSum (e+1):ℝ) ≤ (r.env.ratio e:ℝ)*(r.env.knot (e+1):ℝ) := by exact_mod_cast hv.2
  have hlast := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left he₀ (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left he₁ ht.1))
  calc
    _ ≤ ((r.env.ratio e:ℝ)*r.env.profile x)/unit := by
      apply (le_div_iff₀ (by positivity : 0 < (unit:ℝ))).mpr
      linarith only [hlast,congrArg (fun z : ℝ => (r.env.ratio e:ℝ)*z) hden]
    _ = _ := by ring

end Favard.BalancedPositiveCert
