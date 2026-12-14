import Favard.FlatRunMesh16777216From1To4Upper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh16777216From1To4Upper
open RunChecks
private theorem piece16776802 : CheckedRange (upperCellOK row v) 16776802 1 :=
  upperSegment_checked row profile 16776802 1 (by decide +kernel)
private theorem piece16776803 : CheckedRange (upperCellOK row v) 16776803 4 :=
  upperSegment_checked row profile 16776803 4 (by decide +kernel)
private theorem piece16776807 : CheckedRange (upperCellOK row v) 16776807 1 :=
  upperSegment_checked row profile 16776807 1 (by decide +kernel)
private theorem piece16776808 : CheckedRange (upperCellOK row v) 16776808 1 :=
  upperSegment_checked row profile 16776808 1 (by decide +kernel)
private theorem piece16776809 : CheckedRange (upperCellOK row v) 16776809 16 :=
  upperSegment_checked row profile 16776809 16 (by decide +kernel)
private theorem piece16776825 : CheckedRange (upperCellOK row v) 16776825 1 :=
  upperSegment_checked row profile 16776825 1 (by decide +kernel)
private theorem piece16776826 : CheckedRange (upperCellOK row v) 16776826 1 :=
  upperSegment_checked row profile 16776826 1 (by decide +kernel)
private theorem piece16776827 : CheckedRange (upperCellOK row v) 16776827 4 :=
  upperSegment_checked row profile 16776827 4 (by decide +kernel)
private theorem piece16776831 : CheckedRange (upperCellOK row v) 16776831 1 :=
  upperSegment_checked row profile 16776831 1 (by decide +kernel)
private theorem piece16776832 : CheckedRange (upperCellOK row v) 16776832 1 :=
  upperSegment_checked row profile 16776832 1 (by decide +kernel)
private theorem piece16776833 : CheckedRange (upperCellOK row v) 16776833 256 :=
  upperSegment_checked row profile 16776833 256 (by decide +kernel)
private theorem piece16777089 : CheckedRange (upperCellOK row v) 16777089 1 :=
  upperSegment_checked row profile 16777089 1 (by decide +kernel)
private theorem piece16777090 : CheckedRange (upperCellOK row v) 16777090 1 :=
  upperSegment_checked row profile 16777090 1 (by decide +kernel)
private theorem piece16777091 : CheckedRange (upperCellOK row v) 16777091 4 :=
  upperSegment_checked row profile 16777091 4 (by decide +kernel)
private theorem piece16777095 : CheckedRange (upperCellOK row v) 16777095 1 :=
  upperSegment_checked row profile 16777095 1 (by decide +kernel)
private theorem piece16777096 : CheckedRange (upperCellOK row v) 16777096 1 :=
  upperSegment_checked row profile 16777096 1 (by decide +kernel)
private theorem piece16777097 : CheckedRange (upperCellOK row v) 16777097 16 :=
  upperSegment_checked row profile 16777097 16 (by decide +kernel)
private theorem piece16777113 : CheckedRange (upperCellOK row v) 16777113 1 :=
  upperSegment_checked row profile 16777113 1 (by decide +kernel)
private theorem piece16777114 : CheckedRange (upperCellOK row v) 16777114 1 :=
  upperSegment_checked row profile 16777114 1 (by decide +kernel)
private theorem piece16777115 : CheckedRange (upperCellOK row v) 16777115 4 :=
  upperSegment_checked row profile 16777115 4 (by decide +kernel)
private theorem piece16777119 : CheckedRange (upperCellOK row v) 16777119 1 :=
  upperSegment_checked row profile 16777119 1 (by decide +kernel)
private theorem piece16777120 : CheckedRange (upperCellOK row v) 16777120 1 :=
  upperSegment_checked row profile 16777120 1 (by decide +kernel)
private theorem piece16777121 : CheckedRange (upperCellOK row v) 16777121 64 :=
  upperSegment_checked row profile 16777121 64 (by decide +kernel)
private theorem piece16777185 : CheckedRange (upperCellOK row v) 16777185 1 :=
  upperSegment_checked row profile 16777185 1 (by decide +kernel)
private theorem piece16777186 : CheckedRange (upperCellOK row v) 16777186 1 :=
  upperSegment_checked row profile 16777186 1 (by decide +kernel)
private theorem piece16777187 : CheckedRange (upperCellOK row v) 16777187 4 :=
  upperSegment_checked row profile 16777187 4 (by decide +kernel)
private theorem piece16777191 : CheckedRange (upperCellOK row v) 16777191 1 :=
  upperSegment_checked row profile 16777191 1 (by decide +kernel)
private theorem piece16777192 : CheckedRange (upperCellOK row v) 16777192 1 :=
  upperSegment_checked row profile 16777192 1 (by decide +kernel)
private theorem piece16777193 : CheckedRange (upperCellOK row v) 16777193 16 :=
  upperSegment_checked row profile 16777193 16 (by decide +kernel)
private theorem piece16777209 : CheckedRange (upperCellOK row v) 16777209 1 :=
  upperSegment_checked row profile 16777209 1 (by decide +kernel)
private theorem piece16777210 : CheckedRange (upperCellOK row v) 16777210 1 :=
  upperSegment_checked row profile 16777210 1 (by decide +kernel)
private theorem piece16777211 : CheckedRange (upperCellOK row v) 16777211 4 :=
  upperSegment_checked row profile 16777211 4 (by decide +kernel)
private theorem piece16777215 : CheckedRange (upperCellOK row v) 16777215 1 :=
  upperSegment_checked row profile 16777215 1 (by decide +kernel)
private theorem whole16776802_5 : CheckedRange (upperCellOK row v) 16776802 5 :=
  checkedRange_join (start:=16776802) (n:=1) (m:=4) piece16776802 piece16776803
private theorem whole16776807_2 : CheckedRange (upperCellOK row v) 16776807 2 :=
  checkedRange_join (start:=16776807) (n:=1) (m:=1) piece16776807 piece16776808
private theorem whole16776809_17 : CheckedRange (upperCellOK row v) 16776809 17 :=
  checkedRange_join (start:=16776809) (n:=16) (m:=1) piece16776809 piece16776825
private theorem whole16776826_5 : CheckedRange (upperCellOK row v) 16776826 5 :=
  checkedRange_join (start:=16776826) (n:=1) (m:=4) piece16776826 piece16776827
private theorem whole16776831_2 : CheckedRange (upperCellOK row v) 16776831 2 :=
  checkedRange_join (start:=16776831) (n:=1) (m:=1) piece16776831 piece16776832
private theorem whole16776833_257 : CheckedRange (upperCellOK row v) 16776833 257 :=
  checkedRange_join (start:=16776833) (n:=256) (m:=1) piece16776833 piece16777089
private theorem whole16777090_5 : CheckedRange (upperCellOK row v) 16777090 5 :=
  checkedRange_join (start:=16777090) (n:=1) (m:=4) piece16777090 piece16777091
private theorem whole16777095_2 : CheckedRange (upperCellOK row v) 16777095 2 :=
  checkedRange_join (start:=16777095) (n:=1) (m:=1) piece16777095 piece16777096
private theorem whole16777097_17 : CheckedRange (upperCellOK row v) 16777097 17 :=
  checkedRange_join (start:=16777097) (n:=16) (m:=1) piece16777097 piece16777113
private theorem whole16777114_5 : CheckedRange (upperCellOK row v) 16777114 5 :=
  checkedRange_join (start:=16777114) (n:=1) (m:=4) piece16777114 piece16777115
private theorem whole16777119_2 : CheckedRange (upperCellOK row v) 16777119 2 :=
  checkedRange_join (start:=16777119) (n:=1) (m:=1) piece16777119 piece16777120
private theorem whole16777121_65 : CheckedRange (upperCellOK row v) 16777121 65 :=
  checkedRange_join (start:=16777121) (n:=64) (m:=1) piece16777121 piece16777185
private theorem whole16777186_5 : CheckedRange (upperCellOK row v) 16777186 5 :=
  checkedRange_join (start:=16777186) (n:=1) (m:=4) piece16777186 piece16777187
private theorem whole16777191_2 : CheckedRange (upperCellOK row v) 16777191 2 :=
  checkedRange_join (start:=16777191) (n:=1) (m:=1) piece16777191 piece16777192
private theorem whole16777193_17 : CheckedRange (upperCellOK row v) 16777193 17 :=
  checkedRange_join (start:=16777193) (n:=16) (m:=1) piece16777193 piece16777209
private theorem whole16777210_5 : CheckedRange (upperCellOK row v) 16777210 5 :=
  checkedRange_join (start:=16777210) (n:=1) (m:=4) piece16777210 piece16777211
private theorem whole16776802_7 : CheckedRange (upperCellOK row v) 16776802 7 :=
  checkedRange_join (start:=16776802) (n:=5) (m:=2) whole16776802_5 whole16776807_2
private theorem whole16776809_22 : CheckedRange (upperCellOK row v) 16776809 22 :=
  checkedRange_join (start:=16776809) (n:=17) (m:=5) whole16776809_17 whole16776826_5
private theorem whole16776831_259 : CheckedRange (upperCellOK row v) 16776831 259 :=
  checkedRange_join (start:=16776831) (n:=2) (m:=257) whole16776831_2 whole16776833_257
private theorem whole16777090_7 : CheckedRange (upperCellOK row v) 16777090 7 :=
  checkedRange_join (start:=16777090) (n:=5) (m:=2) whole16777090_5 whole16777095_2
private theorem whole16777097_22 : CheckedRange (upperCellOK row v) 16777097 22 :=
  checkedRange_join (start:=16777097) (n:=17) (m:=5) whole16777097_17 whole16777114_5
private theorem whole16777119_67 : CheckedRange (upperCellOK row v) 16777119 67 :=
  checkedRange_join (start:=16777119) (n:=2) (m:=65) whole16777119_2 whole16777121_65
private theorem whole16777186_7 : CheckedRange (upperCellOK row v) 16777186 7 :=
  checkedRange_join (start:=16777186) (n:=5) (m:=2) whole16777186_5 whole16777191_2
private theorem whole16777193_22 : CheckedRange (upperCellOK row v) 16777193 22 :=
  checkedRange_join (start:=16777193) (n:=17) (m:=5) whole16777193_17 whole16777210_5
private theorem whole16776802_29 : CheckedRange (upperCellOK row v) 16776802 29 :=
  checkedRange_join (start:=16776802) (n:=7) (m:=22) whole16776802_7 whole16776809_22
private theorem whole16776831_266 : CheckedRange (upperCellOK row v) 16776831 266 :=
  checkedRange_join (start:=16776831) (n:=259) (m:=7) whole16776831_259 whole16777090_7
private theorem whole16777097_89 : CheckedRange (upperCellOK row v) 16777097 89 :=
  checkedRange_join (start:=16777097) (n:=22) (m:=67) whole16777097_22 whole16777119_67
private theorem whole16777186_29 : CheckedRange (upperCellOK row v) 16777186 29 :=
  checkedRange_join (start:=16777186) (n:=7) (m:=22) whole16777186_7 whole16777193_22
private theorem whole16776802_295 : CheckedRange (upperCellOK row v) 16776802 295 :=
  checkedRange_join (start:=16776802) (n:=29) (m:=266) whole16776802_29 whole16776831_266
private theorem whole16777097_118 : CheckedRange (upperCellOK row v) 16777097 118 :=
  checkedRange_join (start:=16777097) (n:=89) (m:=29) whole16777097_89 whole16777186_29
private theorem whole16776802_413 : CheckedRange (upperCellOK row v) 16776802 413 :=
  checkedRange_join (start:=16776802) (n:=295) (m:=118) whole16776802_295 whole16777097_118
private theorem whole16776802_414 : CheckedRange (upperCellOK row v) 16776802 414 :=
  checkedRange_join (start:=16776802) (n:=413) (m:=1) whole16776802_413 piece16777215
theorem checked16776802 : CheckedRange (upperCellOK row v) 16776802 414 := whole16776802_414
end Favard.BalancedRows.FlatRunMesh16777216From1To4Upper
