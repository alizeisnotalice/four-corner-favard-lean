import Favard.FlatRunMesh4194304From8To16Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From8To16Lower
open RunChecks
private theorem piece4194303 : CheckedRange (lowerCellOK row v) 4194303 1 :=
  lowerSegment_checked row profile 4194303 1 (by decide +kernel)
theorem checked4194303 : CheckedRange (lowerCellOK row v) 4194303 1 := piece4194303
end Favard.BalancedRows.FlatRunMesh4194304From8To16Lower
