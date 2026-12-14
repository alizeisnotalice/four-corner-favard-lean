import Favard.LocalBudget
import Favard.LocalPointwise
import Favard.NearStoppingLaw

/-! The common localized energy law and the resulting near-tiling shell bound. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem localized_energy_law : localizedErrorLaw := by
  obtain ⟨C,hC,h⟩ := localErrorBudget_integral
  refine ⟨C,hC,?_⟩
  intro i r hr hi
  refine ⟨localErrorBudget i r,localErrorBudget_integrable i r,h hi hr,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine ⟨localErrorBudget_nonneg i r t,?_⟩
  intro g hb hL
  exact local_increment_pointwise i r (r/2) (r/8) (by omega) (by omega) hi
    ht.1.le ht.2 (limitingRate t) hL hb

theorem near_tiling_shell_bound : nearShellBound :=
  nearShellBound_of_localized localized_energy_law

theorem results_of_exterior_and_recovery (he : exteriorVanishing) (hi : normalizedShellRecovery) :
    OrderStatement ∧ LimitStatement :=
  results_of_three_estimates near_tiling_shell_bound he (mainShellLimit_of_normalizedShellRecovery hi)

end Favard
