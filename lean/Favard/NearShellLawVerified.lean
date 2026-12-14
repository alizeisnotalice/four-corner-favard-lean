import Favard.BlockLaplaceMeshLimit
import Favard.LaplaceRecoveryMoment

/-! The one-step third moment supplies the jump test. The proved support
moment then recovers actual support and the geometric main-shell coefficient. -/
namespace Favard

theorem normalizedShellRecovery_of_shellStepThirdMoment (hThird : shellStepThirdMoment) :
    normalizedShellRecovery :=
  normalizedShellRecovery_of_shellLaplaceLaw (shellLaplaceLaw_of_shellStepThirdMoment hThird)

theorem mainShellLimit_of_shellStepThirdMoment (hThird : shellStepThirdMoment) : mainShellLimit :=
  mainShellLimit_of_normalizedShellRecovery (normalizedShellRecovery_of_shellStepThirdMoment hThird)

end Favard
