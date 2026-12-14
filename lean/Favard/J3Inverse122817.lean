import Favard.J3Inverse122816
import Favard.J3InverseJoinGeneric
import Favard.CoarseTangent122817.Certificate

/-! The next exact third-gap certificate and its joined prefix. -/
noncomputable section
namespace Favard.J3InverseJoin

theorem inverseMomentThrough122817 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    InverseMomentOn ε 368640 552620 552681 (119098/100000) :=
  appendRescaled (sourceGrid:=81920) (a:=122817) (b:=122818) (ρ:=118912/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (inverseMomentThrough122816 hε hε') (CoarseTangent122817.inverseMoment hε hε')

#print axioms inverseMomentThrough122817
end Favard.J3InverseJoin
