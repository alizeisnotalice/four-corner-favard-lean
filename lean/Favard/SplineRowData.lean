import Mathlib.Data.Int.Basic

/-! Executable integer certificate for the range templates. -/
namespace Favard

/-- A row stores binary-packed unsigned 36-bit ordinates in increasing knot order. -/
structure SplineRow where
  n : ℕ
  a : ℕ
  b : ℕ
  packed : ℕ
  deriving Repr, DecidableEq

namespace SplineRow

def ordinate (r : SplineRow) (i : ℕ) : ℕ := (r.packed >>> (36*i)) % 68719476736

def sample (r : SplineRow) (Y : ℤ) : ℕ :=
  let y := Y.natAbs
  if y ≥ 48*r.n then 0 else
    let k := y/48
    let z := y%48
    (48-z)*r.ordinate k + z*r.ordinate (k+1)

def gapOK (r : SplineRow) (u x : ℤ) : Bool :=
  let q := 4*x
  let a := 4*u
  let b := 144*(r.n:ℤ)-a
  let v := r.sample
  decide (7*v x ≤ 2*(4*v q + 2*(v (q+a)+v (q-a)+v (q+b)+v (q-b)) +
    v (q+a+b)+v (q-a-b)+v (q+a-b)+v (q-a+b)))

def ray (r : SplineRow) (u z : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => r.gapOK u (z+12*(k:ℤ)) && ray r u z k

/-- Number of active normals on a horizontal residue class modulo twelve. -/
def wallCount (u z : ℤ) : ℕ :=
  ([(-2:ℤ),-1,0,1,2].filter fun c => (z+c*u)%12=0).length

def active (r : SplineRow) (u z : ℕ) : Bool :=
  decide ((if u=r.a ∨ u=r.b then 1 else 2) ≤ wallCount u z)

def slice (r : SplineRow) (u : ℕ) : Bool :=
  (List.range 12).all fun z => !active r u z ||
    ray r u z ((48*r.n-z)/12+1)

def knotOK (r : SplineRow) : Bool :=
  (r.ordinate r.n == 0) && (List.range r.n).all fun i =>
    decide ((r.n-i)*1000000000 ≤ 2*r.n*r.ordinate i ∧
      r.n*r.ordinate i ≤ 25*(r.n-i)*1000000000)

/-- Propositional conjunction permits a separate small kernel reduction for
each integer parameter slice. -/
def checkedSlices (r : SplineRow) : ℕ → Prop
  | 0 => True
  | k+1 => checkedSlices r k ∧ slice r (r.a+k) = true

structure Checked (r : SplineRow) : Prop where
  positiveSize : 0 < r.n
  ordered : r.a ≤ r.b
  knots : r.knotOK = true
  slices : r.checkedSlices (r.b+1-r.a)

end SplineRow
end Favard
