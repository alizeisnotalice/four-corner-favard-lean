import Favard.LaplaceRecovery
import Favard.NearSupportMoment

/-! The uniform stopped-energy square moment supplies the moment input
to actual-support recovery. -/

open MeasureTheory Filter
namespace Favard

theorem shellSupportSecondMoment_of_nearSupportMoment : shellSupportSecondMoment := by
  intro γ hγ _ δ hδ _
  obtain ⟨C, hC, h⟩ := nearSupportMoment_power_window hγ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  intro k a hal hau l hll hlu
  exact (hn a hal hau l hll hlu).2

/-- The shell Laplace law (7) implies the normalized recovery of actual support. -/
theorem normalizedShellRecovery_of_shellLaplaceLaw (hLaw : shellLaplaceLaw) :
    normalizedShellRecovery :=
  normalizedShellRecovery_of_laplaceLaw hLaw shellSupportSecondMoment_of_nearSupportMoment

theorem mainShellLimit_of_shellLaplaceLaw (hLaw : shellLaplaceLaw) : mainShellLimit :=
  mainShellLimit_of_normalizedShellRecovery (normalizedShellRecovery_of_shellLaplaceLaw hLaw)

end Favard
