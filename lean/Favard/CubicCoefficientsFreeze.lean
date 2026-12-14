import Favard.KernelDigits

/-! Quantitative summation of the mesh and smooth errors in the freezing recurrence. -/

noncomputable section
open Finset
namespace Favard

/-- The prefix depth at which level `j` is frozen. -/
def cubicFreezeDepth (j : ℕ) : ℕ := 3*j/4

/-- The angular mesh after revealing the frozen prefix. -/
def cubicFreezeMesh (j : ℕ) : ℝ := (4:ℝ)^(-(cubicFreezeDepth j:ℝ))

/-- The frequency scaling remaining after revealing the frozen prefix. -/
def cubicFreezeFrequency (j : ℕ) : ℝ := (4:ℝ)^((j:ℝ)-(cubicFreezeDepth j:ℝ))

/-- The two contributions to the one-step error. -/
def cubicFreezeError (η : ℝ) (j : ℕ) : ℝ :=
  cubicFreezeMesh j * cubicFreezeFrequency j^2 + (cubicFreezeFrequency j)^(-η)

/-- A bound on the total freezing error. -/
def cubicFreezeTotalError (η : ℝ) : ℝ :=
  64/(1-(4:ℝ)^(-1/4:ℝ)) + 1/(1-(4:ℝ)^(-η/4))

theorem cubicFreezeDepth_le (j : ℕ) : cubicFreezeDepth j ≤ j := by unfold cubicFreezeDepth; omega

theorem cubicFreezeMesh_eq_kernelScale (j : ℕ) : cubicFreezeMesh j = kernelScale (cubicFreezeDepth j) := by
  unfold cubicFreezeMesh kernelScale
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), Real.rpow_natCast, one_div, inv_pow]

theorem cubicFreezeFrequency_eq_pow (j : ℕ) : cubicFreezeFrequency j = (4:ℝ)^(j-cubicFreezeDepth j) := by
  unfold cubicFreezeFrequency
  rw [← Real.rpow_natCast, Nat.cast_sub (cubicFreezeDepth_le j)]

private theorem cubicFreezeDepth_bounds (j : ℕ) :
    4*(cubicFreezeDepth j:ℝ) ≤ 3*(j:ℝ) ∧ 3*(j:ℝ) ≤ 4*(cubicFreezeDepth j:ℝ)+4 := by
  unfold cubicFreezeDepth
  constructor <;> exact_mod_cast (by omega : _)

private theorem freeze_pow (a : ℝ) (j : ℕ) : ((4:ℝ)^a)^j = (4:ℝ)^(a*j) := by
  rw [← Real.rpow_natCast ((4:ℝ)^a) j, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]

/-- The mesh contribution decays geometrically, including the rounding of the depth. -/
theorem cubicFreezeMesh_cost (j : ℕ) :
    cubicFreezeMesh j * cubicFreezeFrequency j^2 ≤ 64*((4:ℝ)^(-1/4:ℝ))^j := by
  let m : ℝ := cubicFreezeDepth j
  change (4:ℝ)^(-m) * ((4:ℝ)^((j:ℝ)-m))^2 ≤ _
  rw [freeze_pow, ← Real.rpow_add (by norm_num : (0:ℝ)<4), freeze_pow]
  have h4 : (4:ℝ)^(3:ℝ) = 64 := by norm_num
  rw [← h4, ← Real.rpow_add (by norm_num : (0:ℝ)<4)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h := (cubicFreezeDepth_bounds j).2
  change 3*(j:ℝ) ≤ 4*m+4 at h
  norm_num
  linarith only [h]

/-- The smooth Fourier contribution also decays geometrically. -/
theorem cubicFreezeFrequency_cost {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    (cubicFreezeFrequency j)^(-η) ≤ ((4:ℝ)^(-η/4))^j := by
  unfold cubicFreezeFrequency
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤4), freeze_pow]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h := (cubicFreezeDepth_bounds j).1
  have hm : (j:ℝ)/4 ≤ (j:ℝ)-(cubicFreezeDepth j:ℝ) := by linarith only [h]
  nlinarith only [mul_le_mul_of_nonneg_left hm hη]

/-- The exact mesh and smooth errors are summable with a depth-independent bound. -/
theorem cubicFreezeError_sum {η : ℝ} (hη : 0 < η) :
    Summable (cubicFreezeError η) ∧ ∑' j, cubicFreezeError η j ≤ cubicFreezeTotalError η := by
  let q : ℝ := (4:ℝ)^(-1/4:ℝ)
  let r : ℝ := (4:ℝ)^(-η/4)
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (64:ℝ)
  have hr := summable_geometric_of_lt_one hr₀ hr₁
  have hdom := hq.add hr
  have hpoint (j : ℕ) : cubicFreezeError η j ≤ 64*q^j + r^j :=
    add_le_add (cubicFreezeMesh_cost j) (cubicFreezeFrequency_cost hη.le j)
  have hs : Summable (cubicFreezeError η) :=
    Summable.of_nonneg_of_le (fun j => by unfold cubicFreezeError cubicFreezeMesh cubicFreezeFrequency; positivity)
      hpoint hdom
  refine ⟨hs, (hs.tsum_le_tsum hpoint hdom).trans_eq ?_⟩
  rw [hq.tsum_add hr, tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, tsum_geometric_of_lt_one hr₀ hr₁]
  simp only [cubicFreezeTotalError, q, r, div_eq_mul_inv, one_mul]

private theorem freezing_recurrence_partial {B e : ℕ → ℝ} {m : ℕ → ℕ} {N : ℕ} {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (he : ∀ j, 0 ≤ e j) (hm : ∀ j, m j ≤ j)
    (hinit : ∀ j ≤ N, B j ≤ B₀)
    (hstep : ∀ j, N ≤ j → B (j+1) ≤ B j + e j*B (m j)) (n : ℕ) :
    B n ≤ B₀ * Real.exp (∑ j ∈ range n, e j) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · exact (hinit n hn).trans (le_mul_of_one_le_right hB₀
        (Real.one_le_exp (sum_nonneg fun j _ => he j)))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hj : N ≤ j := by omega
      have hmj : m j < j+1 := by have := hm j; omega
      have hsum : (∑ k ∈ range (m j), e k) ≤ ∑ k ∈ range j, e k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (hm j)) (fun k _ _ => he k)
      have htail := (ih (m j) hmj).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hB₀)
      let R := B₀*Real.exp (∑ k ∈ range j, e k)
      have hR : 0 ≤ R := mul_nonneg hB₀ (Real.exp_pos _).le
      calc
        _ ≤ B j + e j*B (m j) := hstep j hj
        _ ≤ R + e j*R := add_le_add (ih j (Nat.lt_succ_self j)) (mul_le_mul_of_nonneg_left htail (he j))
        _ = (1+e j)*R := by ring
        _ ≤ Real.exp (e j)*R := mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (e j)]) hR
        _ = _ := by
          dsimp [R]
          rw [sum_range_succ, Real.exp_add]
          ring

/-- Summing the one-step oscillation bounds gives an explicit uniform bound for
all levels of the freezing recurrence, independent of the final depth. -/
theorem cubicFreeze_recurrence_bound {η C B₀ : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    {N : ℕ} {B : ℕ → ℝ} (hinit : ∀ j ≤ N, B j ≤ B₀)
    (hstep : ∀ j, N ≤ j → B (j+1) ≤ B j + C*cubicFreezeError η j*B (cubicFreezeDepth j))
    (n : ℕ) : B n ≤ B₀ * Real.exp (C*cubicFreezeTotalError η) := by
  obtain ⟨hs, hsum⟩ := cubicFreezeError_sum hη
  let e (j : ℕ) := C*cubicFreezeError η j
  have he (j : ℕ) : 0 ≤ e j := by unfold e cubicFreezeError cubicFreezeMesh cubicFreezeFrequency; positivity
  have hpart := freezing_recurrence_partial hB₀ he cubicFreezeDepth_le hinit hstep n
  refine hpart.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₀)
  calc
    _ ≤ ∑' j, e j := (hs.mul_left C).sum_le_tsum _ (fun j _ => he j)
    _ = C*∑' j, cubicFreezeError η j := by simp only [e, tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC

end Favard
