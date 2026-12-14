import Favard.BalancedPositiveCertData

/-! Shared envelope checks and finite block certificates. -/
namespace Favard.BalancedPositiveCert

def Envelope.vertexTest (g : Envelope) (e : ℕ) : Bool :=
  let q := g.ratio ((e:ℤ)-1)
  let w := if e = 4*R then q else min q (g.ratio e)
  decide (g.vertexSum e ≤ w*g.knot e)

theorem Envelope.ratioCheck_of_vertices {g : Envelope}
    (h : ∀ e ≤ 4*R, g.vertexTest e = true) :
    checkRange g.ratioTest 0 (4*R) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Nat.zero_add]
  have h₀ : g.vertexSum i ≤ min (g.ratio ((i:ℤ)-1)) (g.ratio i) * g.knot i := by
    simpa only [Envelope.vertexTest, if_neg (Nat.ne_of_lt hi'), decide_eq_true_eq] using h i (Nat.le_of_lt hi')
  have h₁ := h (i+1) (by omega)
  unfold Envelope.vertexTest at h₁
  have hm : (if i+1 = 4*R then g.ratio (((i+1:ℕ):ℤ)-1)
             else min (g.ratio (((i+1:ℕ):ℤ)-1)) (g.ratio ((i+1:ℕ):ℤ))) ≤ g.ratio i := by
    rw [show (((i+1:ℕ):ℤ)-1) = i by omega]
    split
    · exact le_rfl
    · exact min_le_left ..
  apply decide_eq_true
  constructor
  · exact Nat.le_trans h₀ (Nat.mul_le_mul_right _ (min_le_right ..))
  · exact Nat.le_trans (of_decide_eq_true h₁) (Nat.mul_le_mul_right _ hm)

def Blocks (f : ℕ → Bool) (size : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Blocks f size n ∧ checkRange f (size*n) size = true

theorem Blocks.atIndex {f : ℕ → Bool} {size n i : ℕ} (h : Blocks f size n) (hi : i < size*n) :
    f i = true := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hle : i < size*n
    · exact ih h.1 hle
    · exact checkRange_at h.2 (by omega) (by rwa [← Nat.mul_succ])

theorem Blocks.checkRange {f : ℕ → Bool} {size n length : ℕ}
    (h : Blocks f size n) (hlen : length ≤ size*n) : checkRange f 0 length = true := by
  apply List.all_eq_true.mpr
  intro i hi
  simp only [Nat.zero_add]
  exact h.atIndex (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlen)

end Favard.BalancedPositiveCert
