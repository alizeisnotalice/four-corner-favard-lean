import Mathlib.Data.Int.Basic

/-! Exact integer tests for the positive spatial moments on the balanced endpoint interval. -/
namespace Favard.BalancedPositiveCert

abbrev R : ℕ := 3840
abbrev unit : ℕ := 1000000
abbrev mesh : ℕ := 32
abbrev spacing : ℕ := 480
abbrev Digit := Fin 3 × Fin 3

structure ProbBounds where
  equal : ℕ
  single : ℕ
  opposite : ℕ
  zero : ℕ

def ProbBounds.at (p : ProbBounds) (d : Digit) : ℕ :=
  if d.1 = 1 then
    if d.2 = 1 then p.zero else p.single
  else if d.2 = 1 then p.single
  else if d.1 = d.2 then p.equal else p.opposite

def shiftAt (u : ℤ) (d : Digit) : ℤ :=
  ((d.1.val:ℤ)-1)*u+((d.2.val:ℤ)-1)*(3*(R:ℤ)-u)

def lower (d : Digit) : ℤ := min (shiftAt 5759 d) (shiftAt 5760 d)
def upper (d : Digit) : ℤ := max (shiftAt 5759 d) (shiftAt 5760 d)

def sum9 (f : Digit → ℕ) : ℕ :=
  f (0,0)+f (0,1)+f (0,2)+f (1,0)+f (1,1)+f (1,2)+f (2,0)+f (2,1)+f (2,2)

def maxAt (f : ℤ → ℕ) (a : ℤ) : ℕ → ℕ
  | 0 => f a
  | k+1 => max (f (a+(k+1:ℕ))) (maxAt f a k)

def edgeIndex (e : ℤ) : ℕ := if 0 ≤ e then e.toNat else (-1-e).toNat

/-- The least significant index bit selects the next branch. -/
inductive Digits where
  | leaf : ℕ → Digits
  | branch : Digits → Digits → Digits

def Digits.get : Digits → ℕ → ℕ
  | .leaf x, _ => x
  | .branch a b, i => if i%2 = 0 then a.get (i/2) else b.get (i/2)

/-- Each leaf carries 64 unsigned 32-bit entries. -/
def table (xs : Digits) (k : ℕ) : ℕ :=
  (xs.get (k/64) >>> (32*(k%64))) % 4294967296

structure Envelope where
  p : ProbBounds
  ord : Digits
  ratioTable : Digits

def Envelope.ratio (r : Envelope) (e : ℤ) : ℕ :=
  table r.ratioTable (edgeIndex e)

/-- `spacing` times the spline value at `e/(4*R)`, including both jump endpoints. -/
def Envelope.knot (r : Envelope) (e : ℤ) : ℕ :=
  let n := e.natAbs
  if n ≤ 4*R then
    let q := n/spacing
    let t := n%spacing
    (spacing-t)*r.ord.get q+t*r.ord.get (q+1)
  else 0

def Envelope.vertexSum (r : Envelope) (e : ℤ) : ℕ :=
  4 * sum9 (fun d => r.p.at d *
    maxAt (fun v => r.knot (4*v)) (e+lower d) (upper d-lower d).toNat)

def Envelope.ratioTest (r : Envelope) (e : ℕ) : Bool :=
  let q := r.ratio e
  decide (r.vertexSum e ≤ q*r.knot e ∧ r.vertexSum ((e:ℤ)+1) ≤ q*r.knot ((e:ℤ)+1))

structure Witness where
  env : Envelope
  exponent : ℕ
  rho : ℕ
  weightTable : Digits

def Witness.weight (r : Witness) (j : ℤ) : ℕ :=
  if edgeIndex j < R then table r.weightTable (edgeIndex j) else 1

def Witness.coeff (r : Witness) (e : ℤ) : ℕ :=
  r.weight (e/4) * (r.env.ratio e)^r.exponent

def Witness.adjSum (r : Witness) (j : ℤ) : ℕ :=
  sum9 (fun d => r.env.p.at d * maxAt r.coeff (j-upper d) (upper d-lower d).toNat)

def Witness.adjTest (r : Witness) (j : ℕ) : Bool :=
  decide (0 < r.weight j ∧ r.adjSum j ≤ r.rho * (unit^r.exponent * r.weight j))

def checkRange (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun i => f (start+i))

theorem checkRange_at {f : ℕ → Bool} {s n i : ℕ} (ok : checkRange f s n = true)
    (hs : s ≤ i) (hn : i < s+n) : f i = true := by
  have h := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr (by omega : i-s<n))
  simpa only [Nat.add_sub_of_le hs] using h

structure Checks (r : Witness) : Prop where
  ratio : checkRange r.env.ratioTest 0 (4*R) = true
  adj : checkRange r.adjTest 0 R = true

end Favard.BalancedPositiveCert
