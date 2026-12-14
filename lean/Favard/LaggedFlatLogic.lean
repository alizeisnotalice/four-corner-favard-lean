import Favard.LaggedFlatData

namespace Favard.LaggedSpatial
open Favard.LaggedInverse

def intVertex (a b u x : ℤ) : Prop :=
  ((u=a ∨ u=b) ∧ ∃ c : ℤ, -2 ≤ c ∧ c ≤ 2 ∧ (x+c*u)%12=0) ∨
  ∃ c d : ℤ, c<d ∧ (-2 ≤ c ∧ c ≤ 2 ∧ (x+c*u)%12=0) ∧
    (-2 ≤ d ∧ d ≤ 2 ∧ (x+d*u)%12=0)

theorem flatCheck_endpoint {s b : ℤ} {data k : ℕ} (h : flatCheck s b data k = true)
    {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 2) (h₁ : 0 ≤ 12*(k:ℤ)+j) (h₂ : 12*(k:ℤ)+j ≤ 15360) :
    0 ≤ integerGap s b (flatKnots data) 2879 (12*(k:ℤ)+j) ∧
    0 ≤ integerGap s b (flatKnots data) 2881 (12*(k:ℤ)+j) := by
  unfold flatCheck at h
  simp only [Bool.and_eq_true] at h
  have hj' : j ∈ ([(-2:ℤ),-1,0,1,2] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ht := List.all_eq_true.mp h.1 j hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  constructor
  · omega
  · omega

theorem flatCheck_center {s b : ℤ} {data k : ℕ} (h : flatCheck s b data k = true)
    (hk : k ≤ 1280) : 0 ≤ integerGap s b (flatKnots data) 2880 (12*(k:ℤ)) := by
  unfold flatCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem endWall_index {U X : ℤ} (hU : U = 2879 ∨ U = 2881)
    (hX : 0 ≤ X ∧ X ≤ 15360) (hV : intVertex 2879 2881 U X) :
    ∃ k : ℕ, k ≤ 1280 ∧ ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 ∧ X = 12*(k:ℤ)+j := by
  obtain ⟨c, hc₁, hc₂, hc⟩ : ∃ c : ℤ, -2 ≤ c ∧ c ≤ 2 ∧ (X+c*U)%12=0 := by
    rcases hV with h|h
    · exact h.2
    · obtain ⟨c, d, _, hc, _⟩ := h
      exact ⟨c, hc⟩
  rcases hU with hU|hU
  · subst U
    have hc' : (X-c)%12 = 0 := by omega
    let q := (X-c)/12
    have hq : 0 ≤ q ∧ q ≤ 1280 := by dsimp [q]; omega
    exact ⟨q.toNat, by omega, c, hc₁, hc₂, by dsimp [q] at *; omega⟩
  · subst U
    have hc' : (X+c)%12 = 0 := by omega
    let q := (X+c)/12
    have hq : 0 ≤ q ∧ q ≤ 1280 := by dsimp [q]; omega
    exact ⟨q.toNat, by omega, -c, by omega, by omega, by dsimp [q] at *; omega⟩

theorem flatCheck_sound {s b : ℤ} {data : ℕ}
    (cert : ∀ k : ℕ, k ≤ 1280 → flatCheck s b data k = true)
    (U X : ℤ) (hU₁ : 2879 ≤ U) (hU₂ : U ≤ 2881) (hX₁ : 0 ≤ X) (hX₂ : X ≤ 15360)
    (hv : intVertex 2879 2881 U X) :
    0 ≤ integerGap s b (flatKnots data) U X := by
  by_cases hw : U = 2879 ∨ U = 2881
  · obtain ⟨k, hk, j, hj₁, hj₂, hX⟩ := endWall_index hw ⟨hX₁,hX₂⟩ hv
    rw [hX] at hX₁ hX₂ ⊢
    have h := flatCheck_endpoint (cert k hk) ⟨hj₁,hj₂⟩ hX₁ hX₂
    rcases hw with rfl|rfl
    · exact h.1
    · exact h.2
  have hu : U = 2880 := by omega
  subst U
  have hX : X%12 = 0 := by
    rcases hv with ⟨hw',_⟩ | ⟨c,d,hc,hcw,hdw⟩
    · omega
    · obtain ⟨_,_,hc'⟩ := hcw
      omega
  let k := (X/12).toNat
  have hk : k ≤ 1280 := by dsimp [k]; omega
  have hx : X = 12*(k:ℤ) := by dsimp [k]; omega
  rw [hx]
  exact flatCheck_center (cert k hk) hk

end Favard.LaggedSpatial
