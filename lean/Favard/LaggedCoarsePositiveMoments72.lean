import Favard.LaggedCoarsePositiveMoment72Order6
import Favard.LaggedCoarsePositiveRow72Order9
import Favard.LaggedCoarsePositiveRow72Order12

/-! The spatial moment bounds used for this law in the archived J1 schedule. -/
noncomputable section
open Set MeasureTheory
namespace Favard.LaggedCoarsePositive
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem moment72Order9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-72) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^9) ∧
        (∫ x, (f x)^9) ≤ C * (1435575/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order9) (-72) row72Order9_checked env72_prob env72_ord_positive

theorem moment72Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-72) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (1838530/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order12) (-72) row72Order12_checked env72_prob env72_ord_positive

end Favard.LaggedCoarsePositive
