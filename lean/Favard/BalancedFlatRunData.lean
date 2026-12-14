import Favard.BalancedFlatRunChecks

/-! Decode balanced profile trees from consecutive run coordinates and ordinates. -/
namespace Favard.BalancedRows.RunChecks

private def runCut (word index : Nat) : Nat := (word >>> (72*index)) % 2^32
private def runValue (word index : Nat) : Nat := (word >>> (72*index+32)) % 2^40

def RunProfile.ofPacked (word start count : Nat) : Nat → RunProfile
  | 0 => .leaf (runValue word start)
  | fuel+1 =>
    if count ≤ 1 then .leaf (runValue word start)
    else
      let left := count/2
      let split := start+left
      .branch (runCut word split) (ofPacked word start left fuel)
        (ofPacked word split (count-left) fuel)

end Favard.BalancedRows.RunChecks
