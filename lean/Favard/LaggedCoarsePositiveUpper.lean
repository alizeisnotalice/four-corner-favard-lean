import Favard.LaggedCoarsePositiveMoment
import Favard.LaggedActiveOpposing

/-! Deterministic upper comparisons from the same envelopes, including the endpoints. -/
noncomputable section
open Set Filter MeasureTheory
namespace Favard.LaggedCoarsePositive

theorem upper_certificate_of_checks {r : Witness} (h : ℝ) (ok : Checks r)
    (hp : ProbabilityBounds r.env.p (fun d : Digit => laggedTiltProb h d.1 d.2))
    (hpmax : ∀ d : Digit, laggedTiltProb h d.1 d.2 ≤ 1/4)
    (hord : ∀ i ≤ mesh, 1 ≤ r.env.ord.get i)
    {cap : ℕ} (hcap : ∀ i < 4*R, table r.env.ratioTable i ≤ cap)
    {μ : ℝ} (hμ : 1 ≤ μ) (hrate : (cap:ℝ)/unit ≤ μ) :
    ∃ M : ℝ, ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432),
      LaggedUpperCertificate u h μ r.env.profile M := by
  let p : Digit → ℝ := fun d => laggedTiltProb h d.1 d.2
  obtain ⟨M,hM⟩ := r.env.profile_bdd
  refine ⟨M, fun u hu => ⟨hμ,?_,?_,hM,?_⟩⟩
  · intro x hx
    have hprof := r.env.profile_lower hord (abs_le.mp hx)
    norm_num [spacing] at hprof
    linarith
  · intro x hx
    apply r.env.profile_vanish
    intro h
    exact not_lt_of_ge (abs_le.mpr h) hx
  · intro x hx
    have hU : (R:ℝ)*u ∈ Icc 2303 2305 := by
      constructor <;> norm_num [R] <;> linarith [hu.1,hu.2]
    have hu₀ : 0 < u := by linarith [hu.1]
    have hu₃ : u < 3 := by linarith [hu.2]
    have hop : transfer p (lagShift u) = laggedTiltedTransfer h u := by
      funext f x
      simp only [transfer, p, lagShift, laggedTiltedTransfer, Fintype.sum_prod_type, add_assoc]
    rw [← hop]
    by_cases hxi : x ∈ Ioo (-1:ℝ) 1
    · let e := ⌊4*(R:ℝ)*x⌋
      have hR : 0 < (R:ℝ) := by positivity
      have he₀ : -4*(R:ℤ) ≤ e := by
        apply Int.le_floor.mpr; push_cast
        nlinarith only [mul_pos hR (sub_pos.mpr hxi.1)]
      have he₁ : e < 4*(R:ℤ) := by
        apply Int.floor_lt.mpr; push_cast
        nlinarith only [mul_pos hR (sub_pos.mpr hxi.2)]
      have he : edgeIndex e < 4*R := by unfold edgeIndex; split <;> omega
      have hr : (r.env.ratio e:ℝ)/unit ≤ μ := ((div_le_div_iff_of_pos_right
        (by norm_num [unit] : (0:ℝ) < unit)).2 (by exact_mod_cast hcap _ he)).trans hrate
      exact (ok.transfer_le hp (lagShift_stepBounds hU) hxi).trans
        (mul_le_mul_of_nonneg_right hr (r.env.profile_nonneg x))
    rcases abs_le.mp hx with ⟨hx₀,hx₁⟩
    have hboundary : x = -1 ∨ x = 1 := by
      by_contra! hn
      exact hxi ⟨lt_of_le_of_ne hx₀ (Ne.symm hn.1), lt_of_le_of_ne hx₁ hn.2⟩
    rcases hboundary with rfl|rfl
    · have hz (d : Digit) (hd : d ≠ (2,2)) :
          r.env.profile (4*(-1:ℝ)+lagShift u d) = 0 := by
        apply r.env.profile_vanish
        intro hy
        rcases d with ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> norm_num at hd <;>
          norm_num [lagShift,transferStep] at hy <;> linarith [hy.1]
      have hshift : 4*(-1:ℝ)+lagShift u (2,2) = -1 := by
        norm_num [lagShift,transferStep]
      unfold transfer
      rw [Finset.sum_eq_single (2,2)]
      · rw [hshift]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hpmax (2,2))) (r.env.profile_nonneg (-1)),
          mul_nonneg (sub_nonneg.mpr hμ) (r.env.profile_nonneg (-1))]
      · intro d _ hd
        rw [hz _ hd,mul_zero]
      · simp
    · have hz (d : Digit) (hd : d ≠ (0,0)) :
          r.env.profile (4*(1:ℝ)+lagShift u d) = 0 := by
        apply r.env.profile_vanish
        intro hy
        rcases d with ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> norm_num at hd <;>
          norm_num [lagShift,transferStep] at hy <;> linarith [hy.2]
      have hshift : 4*(1:ℝ)+lagShift u (0,0) = 1 := by
        norm_num [lagShift,transferStep]
        ring
      unfold transfer
      rw [Finset.sum_eq_single (0,0)]
      · rw [hshift]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hpmax (0,0))) (r.env.profile_nonneg 1),
          mul_nonneg (sub_nonneg.mpr hμ) (r.env.profile_nonneg 1)]
      · intro d _ hd
        rw [hz _ hd,mul_zero]
      · simp

end Favard.LaggedCoarsePositive
