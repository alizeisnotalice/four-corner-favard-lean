import Lean.Elab.Term

/-! Input notation for large natural literals stored in low-first hex pieces.
The elaborator constructs a single core natural literal. Certificate arithmetic
continues to be checked in the kernel by the caller. -/

open Lean Elab Term

elab "packedNat%[" pieces:num,* "]" : term => do
  let width := 32768
  let limit := 2^width
  let mut digits : Array Nat := #[]
  for piece in pieces.getElems do
    let some n := piece.raw.isNatLit? | throwErrorAt piece "expected a natural literal"
    if n ≥ limit then
      throwErrorAt piece "packed natural literal piece exceeds 32768 bits"
    digits := digits.push n
  let value := digits.foldr (fun digit high => digit + (high <<< width)) 0
  return mkNatLit value
