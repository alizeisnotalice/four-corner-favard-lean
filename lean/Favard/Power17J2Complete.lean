import Favard.DualPower17Intervals
import Favard.CoarseTangent64384.Certificate
import Favard.CoarseTangent64385.Certificate
import Favard.CoarseTangent64386.Certificate
import Favard.CoarseTangent68986.Certificate
import Favard.CoarseTangent68987.Certificate
import Favard.CoarseTangent49058.Certificate
import Favard.CoarseTangent49059.Certificate

noncomputable section
namespace Favard.Power17J2Complete
open DualPower17

theorem inverseMoment {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    IntervalMoment ((45989:ℝ) / 30720) ((6899:ℝ) / 4608) (1191/1000) ε := by
  have h0 : IntervalMoment (64384/43008) (64385/43008) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent64384.inverseMoment hε hε')
  have h1 : IntervalMoment (64385/43008) (64386/43008) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent64385.inverseMoment hε hε')
  have h2 : IntervalMoment (64386/43008) (64387/43008) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent64386.inverseMoment hε hε')
  have h3 : IntervalMoment (68986/46080) (68987/46080) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent68986.inverseMoment hε hε')
  have h4 : IntervalMoment (68987/46080) (68988/46080) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent68987.inverseMoment hε hε')
  have h5 : IntervalMoment (49058/32768) (49059/32768) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent49058.inverseMoment hε hε')
  have h6 : IntervalMoment (49059/32768) (49060/32768) (1191/1000) ε :=
    IntervalMoment.ofScaled (by norm_num) (by norm_num) (by norm_num)
      (CoarseTangent49059.inverseMoment hε hε')
  have hj1 := IntervalMoment.join (by norm_num) (by norm_num) h0 h1
  have hj2 := IntervalMoment.join (by norm_num) (by norm_num) hj1 h2
  have hj3 := IntervalMoment.join (by norm_num) (by norm_num) hj2 h3
  have hj4 := IntervalMoment.join (by norm_num) (by norm_num) hj3 h4
  have hj5 := IntervalMoment.join (by norm_num) (by norm_num) hj4 h5
  have hj6 := IntervalMoment.join (by norm_num) (by norm_num) hj5 h6
  exact IntervalMoment.restrict (by norm_num) (by norm_num) hj6

#print axioms inverseMoment
end Favard.Power17J2Complete
