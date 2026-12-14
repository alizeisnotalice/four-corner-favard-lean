import Favard.LaggedRunFirstGap
import Favard.LaggedLateExceptional

/-! The first-gap lower runs from the common spatial increment estimate. -/
noncomputable section
namespace Favard

/-- The late exceptional theorem supplies the last input to the archived schedule. -/
theorem laggedAssemblyLateInput_of_space (hspace : LaggedLateSpaceBound) : laggedAssemblyLateInput := by
  obtain ⟨C,H,d,hC,hH,hbound⟩ := laggedLate_exceptional_of_space hspace
  refine ⟨C,H,hC,hH,d,?_⟩
  intro n w hw
  obtain ⟨bad,_,hbad,hgood⟩ := hbound n w hw
  exact ⟨bad,hbad,hgood⟩

theorem laggedFirstGapLowerRuns_of_space (hspace : LaggedLateSpaceBound) : laggedFirstGapLowerRuns :=
  laggedFirstGapLowerRuns_of_late (laggedAssemblyLateInput_of_space hspace)

end Favard
