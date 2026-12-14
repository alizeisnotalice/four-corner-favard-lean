import Favard.SignedTripleSpread

/-! Finite conditional independence for the two projected windows. -/
noncomputable section
open Set Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

private theorem avg_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem avg_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    (𝔼 p, f p) = 𝔼 i : ι, 𝔼 k : κ, f (i,k) := by
  have h := Finset.expect_product (Finset.univ : Finset ι) (Finset.univ : Finset κ) f
  simpa only [Finset.univ_product_univ] using h

def signedEvent (A : Prop) : ℝ := if A then 1 else 0

private theorem signedEvent_nonneg (A : Prop) : 0 ≤ signedEvent A := by
  by_cases h : A <;> simp [signedEvent,h]

private theorem signedEvent_expect_nonneg {ι : Type*} [Fintype ι] (A : ι → Prop) :
    0 ≤ 𝔼 i, signedEvent (A i) := by
  have hzero : (𝔼 _i : ι, (0:ℝ)) = 0 := Finset.expect_const_zero _
  rw [← hzero]
  exact avg_mono (fun i => signedEvent_nonneg (A i))

private theorem spreadHit_le_events {d c z : ℝ} {A V W : Prop}
    (h : A → z ∈ spreadWindow d c → V ∧ W) :
    spreadHit d c A z ≤ signedEvent V*signedEvent W := by
  by_cases ha : A
  · by_cases hz : z ∈ spreadWindow d c
    · obtain ⟨hv,hw⟩ := h ha hz
      simp [spreadHit,hz,ha,signedEvent,hv,hw]
    · rw [spreadHit,indicator_of_notMem hz]
      exact mul_nonneg (signedEvent_nonneg V) (signedEvent_nonneg W)
  · have hz₀ : spreadHit d c A z = 0 := by
      by_cases hz : z ∈ spreadWindow d c <;> simp [spreadHit,ha,hz]
    rw [hz₀]
    exact mul_nonneg (signedEvent_nonneg V) (signedEvent_nonneg W)

private theorem nested_expect_product {κ τ : Type*} [Fintype κ] [Fintype τ]
    {f : κ → ℝ} {g : τ → ℝ} {M N : ℝ}
    (hf : (𝔼 v, f v) ≤ M) (hg : (𝔼 w, g w) ≤ N) (hM : 0 ≤ M) (hg₀ : 0 ≤ 𝔼 w, g w) :
    (𝔼 p : κ × τ, f p.1*g p.2) ≤ M*N := by
  rw [avg_prod, ← Fintype.expect_mul_expect f g]
  exact mul_le_mul hf hg hg₀ hM

set_option diagnostics true in
set_option maxHeartbeats 1600000 in
/-- Conditional independence gives the product of the two window probabilities. -/
theorem spreadHit_avg_bound {ι κ τ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype τ] (d z M N : ℝ) (hM : 0 ≤ M)
    (c : ι × (κ × τ) → ℝ) (A : ι × (κ × τ) → Prop)
    (V : ι → κ → Prop) (W : ι → τ → Prop)
    (hV : ∀ i, (𝔼 v, signedEvent (V i v)) ≤ M)
    (hW : ∀ i, (𝔼 w, signedEvent (W i w)) ≤ N)
    (h : ∀ i v w, A (i,v,w) → z ∈ spreadWindow d (c (i,v,w)) → V i v ∧ W i w) :
    (𝔼 t, spreadHit d (c t) (A t) z) ≤ M*N := by
  let F (i : ι) (p : κ × τ) : ℝ := spreadHit d (c (i,p)) (A (i,p)) z
  let V₀ (i : ι) (v : κ) : ℝ := signedEvent (V i v)
  let W₀ (i : ι) (w : τ) : ℝ := signedEvent (W i w)
  let G (i : ι) (p : κ × τ) : ℝ := V₀ i p.1*W₀ i p.2
  have hlocal (i : ι) (p : κ × τ) : F i p ≤ G i p :=
    spreadHit_le_events (d:=d) (c:=c (i,p)) (z:=z) (A:=A (i,p)) (V:=V i p.1) (W:=W i p.2) (h i p.1 p.2)
  have hfirst (i : ι) : (𝔼 p, F i p) ≤ 𝔼 p, G i p :=
    avg_mono (f:=F i) (g:=G i) (hlocal i)
  have hsecond (i : ι) : (𝔼 p, G i p) ≤ M*N :=
    nested_expect_product (f:=V₀ i) (g:=W₀ i) (hV i) (hW i) hM (signedEvent_expect_nonneg (W i))
  have hthird (i : ι) : (𝔼 p, F i p) ≤ M*N := (hfirst i).trans (hsecond i)
  let S : ι × (κ × τ) → ℝ := fun p => F p.1 p.2
  have houter : (𝔼 i : ι, 𝔼 p : κ × τ, F i p) ≤ 𝔼 _i : ι, M*N :=
    avg_mono (f:=fun i : ι => 𝔼 p : κ × τ, F i p) (g:=fun _ : ι => M*N) hthird
  have houter' : (𝔼 i : ι, 𝔼 p : κ × τ, F i p) ≤ M*N := houter.trans_eq (Fintype.expect_const (M*N))
  change (𝔼 p, S p) ≤ M*N
  exact (avg_prod S).trans_le houter'

end Favard.TripleGeometry
