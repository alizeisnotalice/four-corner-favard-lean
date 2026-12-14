import Favard.FlatRunMesh4194304From1To2Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From1To2Lower
open RunChecks
private theorem piece4194279 : CheckedRange (lowerCellOK row v) 4194279 17 :=
  lowerSegment_checked row profile 4194279 17 (by decide +kernel)
private theorem piece4194296 : CheckedRange (lowerCellOK row v) 4194296 1 :=
  lowerSegment_checked row profile 4194296 1 (by decide +kernel)
private theorem piece4194297 : CheckedRange (lowerCellOK row v) 4194297 5 :=
  lowerSegment_checked row profile 4194297 5 (by decide +kernel)
private theorem piece4194302 : CheckedRange (lowerCellOK row v) 4194302 1 :=
  lowerSegment_checked row profile 4194302 1 (by decide +kernel)
private theorem piece4194303 : CheckedRange (lowerCellOK row v) 4194303 1 :=
  lowerSegment_checked row profile 4194303 1 (by decide +kernel)
private theorem whole4194279_18 : CheckedRange (lowerCellOK row v) 4194279 18 :=
  checkedRange_join (start:=4194279) (n:=17) (m:=1) piece4194279 piece4194296
private theorem whole4194297_6 : CheckedRange (lowerCellOK row v) 4194297 6 :=
  checkedRange_join (start:=4194297) (n:=5) (m:=1) piece4194297 piece4194302
private theorem whole4194279_24 : CheckedRange (lowerCellOK row v) 4194279 24 :=
  checkedRange_join (start:=4194279) (n:=18) (m:=6) whole4194279_18 whole4194297_6
private theorem whole4194279_25 : CheckedRange (lowerCellOK row v) 4194279 25 :=
  checkedRange_join (start:=4194279) (n:=24) (m:=1) whole4194279_24 piece4194303
theorem checked4194279 : CheckedRange (lowerCellOK row v) 4194279 25 := whole4194279_25
end Favard.BalancedRows.FlatRunMesh4194304From1To2Lower
