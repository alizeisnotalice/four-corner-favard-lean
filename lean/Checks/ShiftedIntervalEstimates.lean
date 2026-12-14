import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter Topology
namespace Paper

def firstRate : Prop :=
  ∀ {c : ℝ}, 1/2 < c →
    ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc c (5921/7903)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc c (5921/7903)), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
        energy j t / energyIncrement k t ≤ C*(1+j+W t)

def firstOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(5921/7903), projLength n 1 t) ∧
    (n:ℝ)*(∫ t in (1/2:ℝ)..(5921/7903), projLength n 1 t) ≤ C*Real.log n

def laggedRateFromRuns : Prop :=
  laggedFirstGapLowerRuns → exteriorRateBound (14809/19751) (118511/157969)

def laggedRateFromIncrements : Prop :=
  laggedAssemblyLateInput → exteriorRateBound (14809/19751) (118511/157969)

def laggedRateFromSpace : Prop :=
  LaggedLateSpaceBound → exteriorRateBound (14809/19751) (118511/157969)

def laggedActualRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ,
    IntegrableOn W (Ioc (14809/19751:ℝ) (118511/157969)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (14809/19751:ℝ) (118511/157969)),
        0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
          energy j t / energyIncrement k t ≤ C*(1+j+W t)

def laggedActualSpaceEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : Bool) (h : ℝ) (b : ℕ) {c d : ℝ}, 0 < c → c ≤ d → d < 1 →
    (∫ z in Icc c d, ∫ u, laggedSpaceEnergy e h b u z) ≤
      C*((4:ℝ)^b)^(if e then (3:ℕ) else 1)*CorrelatedPlanar.collision (CorrelatedPlanar.laggedLaw h) b

def middleRemaining : Prop :=
  exteriorRateBound (118511/157969) (1859/2461) →
    (∀ g ∈ (ordinaryDualHoles .middle).drop 3, exteriorRateBound g.1.slope g.2.slope) →
    exteriorRateBound (118511/157969) (45989/46171)

def middleAfterCertificates : Prop :=
  exteriorRateBound (118511/157969) (619/821) →
    (∀ g ∈ (ordinaryDualHoles .middle).drop 3,
      g ≠ ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt) →
        exteriorRateBound g.1.slope g.2.slope) →
    exteriorRateBound (118511/157969) (45989/46171)

def positiveMoment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
    let f := ((laggedTiltedTransfer (-72) u)^[b]) TiltedPositive.one
    Integrable (fun x => (f x)^12) ∧ (∫ x, (f x)^12) ≤ C*(1838530/1000000:ℝ)^b

def remainingRate (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
      energy j t / energyIncrement k t ≤ C*(1+j+W t)

def remainingRefinedMoment (a b : ℝ) : Prop :=
  ∀ e ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      IntegrableOn (fun x => ((relativeProfile n z x)⁻¹)^(17/8:ℝ)) (Icc (-1+e) (1-e)) ∧
      (∫ x in Icc (-1+e) (1-e), ((relativeProfile n z x)⁻¹)^(17/8:ℝ)) ≤ C*(1191/1000:ℝ)^n

def trueRefinedRateTwo : Prop :=
  remainingRefinedMoment (45989/46171) (6899/6925) → remainingRate (45989/46171) (6899/6925)

def trueRefinedRateThree : Prop :=
  remainingRefinedMoment (27631/27665) (138221/138259) → remainingRate (27631/27665) (138221/138259)

def fullAngleAfterCertificates : Prop :=
  remainingRate (5921/7903) (14809/19751) →
  remainingRate (118511/157969) (619/821) →
  (∀ g ∈ (ordinaryDualHoles .middle).drop 3,
    g ≠ ((⟨967,720⟩,⟨1939,1440⟩) : Cover.Pt × Cover.Pt) →
      remainingRate g.1.slope g.2.slope) →
  remainingRefinedMoment (45989/46171) (6899/6925) →
  remainingRate (6899/6925) (27631/27665) →
  remainingRefinedMoment (27631/27665) (138221/138259) →
  remainingRate (138221/138259) 1 →
  (∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    c*Real.log n/n ≤ favardLength n ∧ favardLength n ≤ C*Real.log n/n) ∧
  Tendsto (fun n : ℕ => (n:ℝ)*favardLength n/Real.log n) atTop
    (𝓝 (18/Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * (1+(((1/4:ℝ)^l)/2)^2)^(-(3:ℝ)/2)))
end Paper

#audit_theorem Favard.rate_certifiedPrefixThrough_5921_7903 against Paper.firstRate
#audit_theorem Favard.certified_slopeOrderThrough_5921_7903 against Paper.firstOrder
#audit_theorem Favard.laggedFirstGap_rate_of_lower_runs against Paper.laggedRateFromRuns
#audit_theorem Favard.laggedFirstGap_rate_of_late against Paper.laggedRateFromIncrements
#audit_theorem Favard.laggedFirstGap_rate_of_space against Paper.laggedRateFromSpace
#audit_theorem Favard.laggedFirstGap_rate_actual against Paper.laggedActualRate
#audit_theorem Favard.lagged_space_energy_bound against Paper.laggedActualSpaceEnergy
#audit_theorem Favard.rate_middle_of_dual_holes_after_mesh1440 against Paper.middleRemaining
#audit_theorem Favard.rate_middle_of_dual_holes_after_mesh2880 against Paper.middleAfterCertificates
#audit_theorem Favard.LaggedCoarsePositive.moment72Order12 against Paper.positiveMoment
#audit_theorem Favard.refined_gap_two_rate_of_spatial against Paper.trueRefinedRateTwo
#audit_theorem Favard.refined_gap_three_rate_of_spatial against Paper.trueRefinedRateThree
#audit_theorem Favard.full_results_of_exterior_after_certified_components against Paper.fullAngleAfterCertificates
