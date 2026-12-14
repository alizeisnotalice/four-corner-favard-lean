import Mathlib.Data.Int.Basic

/-! Executable certificate for the finite spatial moment rows. All arithmetic
is exact. A proposed ratio and a positive weight are packed as 32-bit limbs. -/
namespace Favard.BalancedEndpointInverse

structure Template where
  R : ℕ
  D : ℕ  -- coarse knot spacing, in units of 1/R
  A : ℕ
  B : ℕ
  ordinates : ℕ
  ratios : ℕ → ℕ
  weights : ℕ → ℕ

def limb (n i : ℕ) : ℕ := (n >>> (32*i)) % 4294967296
def unit : ℕ := 1000000

def edgeAbs (e : ℤ) := if 0 ≤ e then e.toNat else (-1-e).toNat
def chunkLimb (data : ℕ → ℕ) (i : ℕ) : ℕ := limb (data (i/256)) (i%256)
def ratio (r : Template) (e : ℤ) := chunkLimb r.ratios (edgeAbs e)
def cellWeight (r : Template) (i : ℤ) := if edgeAbs i < r.R then chunkLimb r.weights (edgeAbs i) else 1

/-- Integer-valued refined ordinates, scaled by the coarse knot spacing. -/
def knot (r : Template) (x : ℤ) : ℕ :=
  let y := x.natAbs
  if y ≥ r.R then 0 else
    let q := y / r.D
    let t := y % r.D
    (r.D-t)*limb r.ordinates q + t*limb r.ordinates (q+1)

/-- Four times the numerator interpolant at X = e. -/
def numerator (r : Template) (e : ℤ) : ℕ :=
  let t := (e%4).toNat
  (4-t)*knot r (e/4) + t*knot r (e/4+1)

def digit (r : Template) (U : ℕ) : Fin 4 → ℤ :=
  fun i => match i.val with
    | 0 => 0 | 1 => U | 2 => 3*(r.R:ℤ)-U | _ => 3*(r.R:ℤ)
abbrev Digit := Fin 4 × Fin 4

def delta (r : Template) (U : ℕ) (d : Digit) := digit r U d.1 - digit r U d.2
def lo (r : Template) (d : Digit) := min (delta r r.A d) (delta r r.B d)
def hi (r : Template) (d : Digit) := max (delta r r.A d) (delta r r.B d)

def minAt (v : ℤ → ℕ) (i : ℤ) : ℕ → ℕ
  | 0 => v i
  | k+1 => min (v (i+(k+1:ℕ))) (minAt v i k)
def maxAt (v : ℤ → ℕ) (i : ℤ) : ℕ → ℕ
  | 0 => v i
  | k+1 => max (v (i+(k+1:ℕ))) (maxAt v i k)

def lower (r : Template) (e : ℤ) (d : Digit) :=
  minAt (knot r) (e + lo r d) (hi r d - lo r d).toNat
def upper (r : Template) (i : ℤ) (d : Digit) :=
  maxAt (fun e => cellWeight r (e/4) * ratio r e ^ 6) (i-hi r d) (hi r d - lo r d).toNat

/-- Expanding the sixteen labels makes kernel evaluation independent of instance search. -/
def sum16 (v : Digit → ℕ) :=
  v (0,0)+v (0,1)+v (0,2)+v (0,3)+v (1,0)+v (1,1)+v (1,2)+v (1,3)+
  v (2,0)+v (2,1)+v (2,2)+v (2,3)+v (3,0)+v (3,1)+v (3,2)+v (3,3)

def ratioOK (r : Template) (e : ℤ) : Bool :=
  let v := ratio r e
  decide (unit * numerator r e ≤ v * sum16 (lower r e) ∧
    unit * numerator r (e+1) ≤ v * sum16 (lower r (e+1)))
def dualOK (r : Template) (i : ℤ) (num : ℕ := 23) (den : ℕ := 10) : Bool :=
  decide (den * sum16 (upper r i) ≤ num * 16 * unit^6 * cellWeight r i)

def checkRange (test : ℕ → Bool) (lo n : ℕ) := (List.range n).all (fun k => test (lo+k))

def posTest (r : Template) (k : ℕ) := decide (0 < knot r k ∧ 0 < cellWeight r k)
def edgeTest (r : Template) (k : ℕ) := ratioOK r k && ratioOK r (-(k:ℤ)-1)
def cellTest (r : Template) (k : ℕ) (num : ℕ := 23) (den : ℕ := 10) :=
  dualOK r k num den && dualOK r (-(k:ℤ)-1) num den
def checkedBlocks (t : ℕ → Bool) : ℕ → Prop
  | 0 => True
  | n+1 => checkedBlocks t n ∧ checkRange t (32*n) 32 = true

structure Checked (r : Template) (num : ℕ := 23) (den : ℕ := 10) : Prop where
  size : 0 < r.R ∧ r.R%32 = 0
  range : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R
  positive : checkedBlocks (posTest r) (r.R/32)
  edges : checkedBlocks (edgeTest r) (4*r.R/32)
  cells : checkedBlocks (fun k => cellTest r k num den) (r.R/32)
theorem checkRange_at {t : ℕ → Bool} {l m k : ℕ} (h : checkRange t l m = true)
    (hle : l ≤ k) (hlt : k < l+m) : t k = true := by
  have h' := List.all_eq_true.mp h (k-l) (List.mem_range.mpr (by omega : k-l < m))
  simpa only [Nat.add_sub_of_le hle] using h'

theorem checkedBlocks_of_range {t : ℕ → Bool} {n : ℕ}
    (h : ∀ k < 32*n, t k = true) : checkedBlocks t n := by
  induction n with
  | zero => trivial
  | succ n ih =>
      refine ⟨ih (fun k hk => h k (by omega)), List.all_eq_true.mpr (fun i hi => ?_)⟩
      have hm := List.mem_range.mp hi
      exact h _ (by omega)

theorem checkedBlocks_of_checkRange {t : ℕ → Bool} {n : ℕ}
    (h : checkRange t 0 (32*n) = true) : checkedBlocks t n :=
  checkedBlocks_of_range fun k hk => checkRange_at h (Nat.zero_le _) (by omega)

def checkedUniformBlocks (t : ℕ → Bool) (b : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => checkedUniformBlocks t b n ∧ checkRange t (b*n) b = true

theorem checkedUniformBlocks_at {t : ℕ → Bool} {b n k : ℕ}
    (h : checkedUniformBlocks t b n) (hk : k < b*n) : t k = true := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
      by_cases hb : k < b*n
      · exact ih h.1 hb
      · exact checkRange_at h.2 (by omega) (by rw [← Nat.mul_succ]; exact hk)
end Favard.BalancedEndpointInverse
