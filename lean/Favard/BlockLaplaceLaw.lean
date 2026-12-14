import Favard.BlockLaplaceTelescope
import Favard.LaplaceRecoveryWindow

/-! Summed fixed-parameter block errors imply the shell Laplace law. -/
noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

/-- A finite partition of the n levels. Repeated cuts are harmless. -/
structure LaplaceBlockMesh (n : ℕ) where
  count : ℕ
  cut : ℕ → ℕ
  mono : Monotone cut
  start_eq : cut 0 = 0
  end_eq : cut count = n

def LaplaceBlockMesh.squareSize {n : ℕ} (B : LaplaceBlockMesh n) : ℝ :=
  ∑ i ∈ range B.count, (((B.cut (i+1):ℝ)-(B.cut i:ℝ))/(n:ℝ))^2

def LaplaceBlockMesh.taylorError {n : ℕ} (B : LaplaceBlockMesh n) (A t : ℝ) : ℝ :=
  ∑ i ∈ range B.count, blockTaylorError (B.cut i) (B.cut (i+1)) t
    (blockParameter n (B.cut (i+1)) A (tilt t))

theorem LaplaceBlockMesh.squareSize_le_of_step_le {n : ℕ} (B : LaplaceBlockMesh n)
    (hn : 0 < n) {L : ℝ} (hL : ∀ i < B.count, (B.cut (i+1):ℝ)-(B.cut i:ℝ) ≤ L) :
    B.squareSize ≤ L/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let f := fun i => (B.cut i:ℝ)/(n:ℝ)
  have hdiff i : ((B.cut (i+1):ℝ)-(B.cut i:ℝ))/(n:ℝ) = f (i+1)-f i := sub_div _ _ _
  calc
    _ ≤ ∑ i ∈ range B.count, (L/(n:ℝ))*(f (i+1)-f i) := by
      apply sum_le_sum
      intro i hi
      rw [← hdiff, pow_two]
      have hpos : (B.cut i:ℝ) ≤ B.cut (i+1) := by exact_mod_cast B.mono (Nat.le_succ i)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hL i (mem_range.mp hi)) hn'.le)
        (div_nonneg (sub_nonneg.mpr hpos) hn'.le)
    _ = _ := by rw [← mul_sum,sum_range_sub]; simp [f,B.end_eq,B.start_eq,hn.ne']

/-- The averaged remainder estimate (6), including the terminal short block.
A summable nonnegative upper bound can be supplied directly by estimating
each block. Multiplication by n cancels the shell length a in (6). -/
def blockTaylorShellBudget : Prop :=
  ∀ A : ℝ, 0 < A → ∀ η : ℝ, 0 < η → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, let a := radius (k+1)
      (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
      ∃ B : LaplaceBlockMesh n, B.squareSize ≤ η ∧ ∃ E : ℝ → ℝ,
        IntervalIntegrable E volume (1/2+a) (1/2+2*a) ∧
        (∀ t ∈ Icc (1/2+a) (1/2+2*a), B.taylorError A t ≤ E t) ∧
        (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), E t) ≤ η

theorem terminalShellLaplaceLaw_of_blockTaylorShellBudget (h : blockTaylorShellBudget) :
    terminalShellLaplaceLaw := by
  intro A hA ε hε γ hγ hγ'
  let η := ε/(3+A^3)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηe : (3+A^3)*η = ε := by dsimp [η]; field_simp
  have hg := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [h A hA η hη γ hγ hγ', eventually_gt_atTop (0:ℕ),
    hg.eventually_ge_atTop (2*A^2/η)] with n hB hn hpow
  intro k a halo hahi
  obtain ⟨B, hmesh, E, hEi, hE, hEs⟩ := hB k halo hahi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn' _).trans_le halo
  have hau : a ≤ 1/4 := by
    change (1/2:ℝ)^((k+1)+1) ≤ 1/4
    calc
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  have hid : (n:ℝ)*(n:ℝ)^(-1+γ) = (n:ℝ)^γ := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-1+γ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hscale : 2*A^2/η ≤ (n:ℝ)*a := by
    change 2*A^2/η ≤ (n:ℝ)^γ at hpow
    exact hpow.trans (hid ▸ mul_le_mul_of_nonneg_left halo hn'.le)
  have hp (t : ℝ) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
      a/2 ≤ tilt t ∧ tilt t ≤ 2*a := by
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    have ht₁ : t ≤ 1 := by linarith [ht.2]
    have hden : 0 < 1+t := by linarith
    constructor
    · apply (le_div_iff₀ hden).mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht₁),ht.1]
    · apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg ha.le ht₀,ht.2]
  have hnp t (ht : t ∈ Icc (1/2+a) (1/2+2*a)) : 0 < (n:ℝ)*tilt t ∧ tilt t ≤ 1 :=
    ⟨mul_pos hn' (by linarith [(hp t ht).1]),by linarith [(hp t ht).2]⟩
  have hFi := ((intervalIntegrable_normalizedShellLaplace ha hA hnp).sub
    (intervalIntegrable_const (c:=A/(1+A)))).abs
  let C := A^3*η+η
  have hmaj t (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
      |normalizedShellLaplace n A t - A/(1+A)| ≤ (2*a*(n:ℝ))*E t + C := by
    have hpr := hp t ht
    have hpt : 0 < tilt t := by linarith
    have h₁ := normalizedShellLaplace_telescope B.cut B.mono B.start_eq B.end_eq hn hA hpt
    change _ ≤ ((n:ℝ)*tilt t)*B.taylorError A t+A^3*B.squareSize+A^2/((n:ℝ)*tilt t) at h₁
    have herr : 0 ≤ B.taylorError A t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hpr.2 hn'.le) (hE t ht) herr
      (mul_nonneg hn'.le (by positivity))
    have h₃ : A^2/((n:ℝ)*tilt t) ≤ η := by
      apply (div_le_iff₀ (hnp t ht).1).mpr
      have hh := (div_le_iff₀ hη).mp hscale
      nlinarith only [hh,mul_le_mul_of_nonneg_left hpr.1 (mul_nonneg hη.le hn'.le)]
    dsimp [C]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hmesh (show 0 ≤ A^3 by positivity),h₃]
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  apply (intervalIntegral.integral_mono_on hab hFi ((hEi.const_mul _).add intervalIntegrable_const) hmaj).trans
  rw [intervalIntegral.integral_add (hEi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  dsimp [C]
  nlinarith only [mul_le_mul_of_nonneg_left hEs (show 0 ≤ 2*a by positivity),
    congrArg (fun x => a*x) hηe]

theorem shellLaplaceLaw_of_blockTaylorShellBudget (h : blockTaylorShellBudget) : shellLaplaceLaw :=
  shellLaplaceLaw_of_terminalShellLaplaceLaw (terminalShellLaplaceLaw_of_blockTaylorShellBudget h)

end Favard
