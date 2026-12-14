import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter Topology
namespace Paper

def paperExteriorRate (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
      energy j t / energyIncrement k t ≤ C*(1+j+W t)

def paperRefinedMoment (a b : ℝ) : Prop :=
  ∀ e ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^(17/8:ℝ)) (Icc (-1+e) (1-e)) ∧
      (∫ x in Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^(17/8:ℝ)) ≤ C*(1191/1000:ℝ)^n

def secondGap : Prop := paperExteriorRate (45989/46171) (6899/6925)
def middleFirst : Prop := paperExteriorRate (118511/157969) (59257/78983)
def middle12 : Prop := paperExteriorRate (521/559) (529/551)
def middle14 : Prop := paperExteriorRate (1069/1091) (11431/11609)
def thirdOrdinaryLeft : Prop := paperExteriorRate (6899/6925) (68993/69247)
def thirdGapPrefix : Prop := paperExteriorRate (27631/27665) (61409/61471)
def thirdGapExtendedPrefix : Prop := paperExteriorRate (27631/27665) (331615/331937)
def middleFirstExtended : Prop := paperExteriorRate (59257/78983) (2963/3949)
def thirdRightPrefix : Prop := paperExteriorRate (4313/4327) (34507/34613)
def thirdRightRegrid : Prop := paperExteriorRate (34507/34613) (4601/4615)
def balancedEndpoint : Prop := paperExteriorRate (138221/138259) 1
def middleFirstAfter474 : Prop := paperExteriorRate (2963/3949) (14821/19739)
def middleFirstAfter419 : Prop := paperExteriorRate (14821/19739) (2471/3289)
def middleFirstComplete : Prop := paperExteriorRate (118511/157969) (55/73)
def thirdRightRegridPrefix : Prop := paperExteriorRate (34507/34613) (69053/69187)
def r37ThirdRightRegridSuffix : Prop := paperExteriorRate (17269/17291) (27631/27665)
def r37ThirdGapMiddleExtended : Prop := paperExteriorRate (15353/15367) (2559/2561)
def thirdGapJointMiddle : Prop := paperExteriorRate (82907/82981) (2559/2561)
def middle14MixedPrefix : Prop := paperExteriorRate (11431/11609) (431/433)
def r35Middle14Complete : Prop := paperExteriorRate (1069/1091) (45989/46171)
def thirdGapExtendedTail : Prop := paperExteriorRate (6911/6913) (138221/138259)
def thirdGapTail : Prop := paperExteriorRate (49145/49159) (138221/138259)

def fullAfterCertificates : Prop :=
  ∀
    (_ : paperExteriorRate (69053/69187) (17269/17291))
    (_ : paperRefinedMoment (331615/331937) (15353/15367))
    (_ : paperRefinedMoment (2559/2561) (6911/6913)),
    (∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
      c*Real.log n/n ≤ favardLength n ∧ favardLength n ≤ C*Real.log n/n) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*favardLength n/Real.log n) atTop
      (𝓝 (18/Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * (1+(((1/4:ℝ)^l)/2)^2)^(-(3:ℝ)/2)))

end Paper

#audit_theorem Favard.Power17J2Rate.exteriorRate against Paper.secondGap
#audit_theorem Favard.rate_middle_first_571To573 against Paper.middleFirst
#audit_theorem Favard.rate_middle_dual_hole12 against Paper.middle12
#audit_theorem Favard.rate_middle_dual_hole14_prefix against Paper.middle14
#audit_theorem Favard.certified_rate_rows579_584 against Paper.thirdOrdinaryLeft
#audit_theorem Favard.refined_gap_three_prefix_rate against Paper.thirdGapPrefix
#audit_theorem Favard.refined_gap_three_tail_rate against Paper.thirdGapTail
#audit_theorem Favard.full_results_of_remaining_exterior_certificates against Paper.fullAfterCertificates
#audit_theorem Favard.refined_gap_three_extended_prefix_rate against Paper.thirdGapExtendedPrefix
#audit_theorem Favard.rate_middle_first_517To519 against Paper.middleFirstExtended
#audit_theorem Favard.third_right_verified_prefix against Paper.thirdRightPrefix
#audit_theorem Favard.third_right_first_checked_regrid against Paper.thirdRightRegrid
#audit_theorem Favard.BalancedSchedule.balancedEndpoint_rate_actual against Paper.balancedEndpoint
#audit_theorem Favard.rate_middle_first_463To474 against Paper.middleFirstAfter474
#audit_theorem Favard.rate_middle_first_415To419 against Paper.middleFirstAfter419
#audit_theorem Favard.rate_middle_first_ordinary_actual against Paper.middleFirstComplete
#audit_theorem Favard.third_right_checked_regrid_prefix against Paper.thirdRightRegridPrefix
#audit_theorem Favard.refined_gap_three_joint_middle_rate against Paper.thirdGapJointMiddle
#audit_theorem Favard.middle14_mixed_checked_prefix against Paper.middle14MixedPrefix
#audit_theorem Favard.refined_gap_three_extended_tail_rate against Paper.thirdGapExtendedTail
#audit_theorem Favard.rate_middle_dual_hole14_actual against Paper.r35Middle14Complete
#audit_theorem Favard.third_right_checked_regrid_suffix against Paper.r37ThirdRightRegridSuffix
#audit_theorem Favard.refined_gap_three_middle_extended_rate against Paper.r37ThirdGapMiddleExtended

-- Third-band certificate audit
namespace Paper

def verifiedThirdOrdinaryLeft : Prop := paperExteriorRate (69053/69187) (13811/13837)
def verifiedThirdOrdinaryRight : Prop := paperExteriorRate (1535/1537) (17269/17291)
def verifiedThirdGapBeforeLeft : Prop := paperRefinedMoment (331615/331937) (10363/10373)
def verifiedThirdGapAfterRight : Prop := paperRefinedMoment (196579/196637) (6911/6913)

noncomputable def projectionMean (n : ℕ) : ℝ :=
  (∫ θ in (0:ℝ)..Real.pi, volume.real
    ((fun z : ℝ × ℝ => Real.cos θ * z.1 + Real.sin θ * z.2) ''
      (cantor n ×ˢ cantor n))) / Real.pi

def fullProjectionOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * Real.log n/n ≤ projectionMean n ∧ projectionMean n ≤ C * Real.log n/n

def fullProjectionLimit : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ) * projectionMean n / Real.log n) atTop
    (𝓝 (18 / Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * (1+(((1/4:ℝ)^l)/2)^2)^(-(3:ℝ)/2)))

def fullProjectionResults : Prop :=
  paperExteriorRate (13811/13837) (1535/1537) →
  paperRefinedMoment (10363/10373) (15353/15367) →
  paperRefinedMoment (2559/2561) (196579/196637) →
  fullProjectionOrder ∧ fullProjectionLimit

end Paper

#audit_theorem Favard.verifiedThirdOrdinaryLeft against Paper.verifiedThirdOrdinaryLeft
#audit_theorem Favard.verifiedThirdOrdinaryRight against Paper.verifiedThirdOrdinaryRight
#audit_theorem Favard.verifiedThirdGapBeforeLeft against Paper.verifiedThirdGapBeforeLeft
#audit_theorem Favard.verifiedThirdGapAfterRight against Paper.verifiedThirdGapAfterRight
#audit_theorem Favard.full_results_of_third_intervals against Paper.fullProjectionResults

-- Complete third intervals
namespace Paper

def verifiedThirdOrdinary27To28 : Prop := paperExteriorRate (13811/13837) (7673/7687)
def verifiedThirdOrdinary29To31 : Prop := paperExteriorRate (7673/7687) (8185/8199)
def verifiedThirdOrdinary32To35 : Prop := paperExteriorRate (8185/8199) (30697/30743)
def verifiedThirdOrdinary36To39 : Prop := paperExteriorRate (30697/30743) (1535/1537)
def verifiedThirdGapBeforeInterior : Prop := paperRefinedMoment (10363/10373) (15353/15367)
def verifiedThirdGapAfter20To22 : Prop := paperRefinedMoment (2559/2561) (82913/82975)
def verifiedThirdGapAfter23To26 : Prop := paperRefinedMoment (82913/82975) (55277/55315)
def verifiedThirdGapAfter27To31 : Prop := paperRefinedMoment (55277/55315) (61423/61457)
def verifiedThirdGapAfter32To36 : Prop := paperRefinedMoment (61423/61457) (122851/122909)
def verifiedThirdGapAfter37To41 : Prop := paperRefinedMoment (122851/122909) (5183/5185)
def verifiedThirdGapAfter42To47 : Prop := paperRefinedMoment (5183/5185) (196579/196637)
def thirdOrdinaryRate : Prop := paperExteriorRate (13811/13837) (1535/1537)
def thirdGapAfterMoment : Prop := paperRefinedMoment (2559/2561) (196579/196637)

def finalResults : Prop := fullProjectionOrder ∧ fullProjectionLimit

def finalDigits : Prop :=
  let K := 18 / Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * (1+(((1/4:ℝ)^l)/2)^2)^(-(3:ℝ)/2)
  4.90166747677412907822 < K ∧ K < 4.90166747677412907823

def finalAsymptotic : Prop :=
  Asymptotics.IsEquivalent atTop projectionMean (fun n : ℕ =>
    (18 / Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * (1+(((1/4:ℝ)^l)/2)^2)^(-(3:ℝ)/2)) *
      Real.log n / n)

end Paper

#audit_theorem Favard.verifiedThirdOrdinary27To28 against Paper.verifiedThirdOrdinary27To28
#audit_theorem Favard.verifiedThirdOrdinary29To31 against Paper.verifiedThirdOrdinary29To31
#audit_theorem Favard.verifiedThirdOrdinary32To35 against Paper.verifiedThirdOrdinary32To35
#audit_theorem Favard.verifiedThirdOrdinary36To39 against Paper.verifiedThirdOrdinary36To39
#audit_theorem Favard.verifiedThirdGapBeforeInterior against Paper.verifiedThirdGapBeforeInterior
#audit_theorem Favard.verifiedThirdGapAfter20To22 against Paper.verifiedThirdGapAfter20To22
#audit_theorem Favard.verifiedThirdGapAfter23To26 against Paper.verifiedThirdGapAfter23To26
#audit_theorem Favard.verifiedThirdGapAfter27To31 against Paper.verifiedThirdGapAfter27To31
#audit_theorem Favard.verifiedThirdGapAfter32To36 against Paper.verifiedThirdGapAfter32To36
#audit_theorem Favard.verifiedThirdGapAfter37To41 against Paper.verifiedThirdGapAfter37To41
#audit_theorem Favard.verifiedThirdGapAfter42To47 against Paper.verifiedThirdGapAfter42To47
#audit_theorem Favard.thirdOrdinaryRate against Paper.thirdOrdinaryRate
#audit_theorem Favard.thirdGapAfterMoment against Paper.thirdGapAfterMoment
#audit_theorem Favard.coefficient_decimal against Paper.finalDigits
#audit_theorem Favard.full_results against Paper.finalResults
#audit_theorem Favard.favard_order against Paper.fullProjectionOrder
#audit_theorem Favard.favard_limit against Paper.fullProjectionLimit
#audit_theorem Favard.favard_asymptotic against Paper.finalAsymptotic
