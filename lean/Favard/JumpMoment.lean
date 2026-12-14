import Favard.LaplaceRecovery
import Favard.SignedChangeAngular
import Mathlib.Algebra.Order.Chebyshev

/-! From shell third absolute moments of one-step signed changes to a
quantitative truncation bound for the sum over full blocks. -/

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace Favard

def blockJump (s L : ℕ) (t x : ℝ) : ℝ := Z (s+L) t x - Z s t x

def blockJumpTail (s L : ℕ) (cut t x : ℝ) : ℝ :=
  if cut < |blockJump s L t x| then (blockJump s L t x)^2 else 0

def jumpShellMean (a : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (1/2+a)..(1/2+2*a), ∫ x in Icc (0:ℝ) 1, F t x) / a

private theorem jump_zero_off_hull {t x : ℝ} (ht : 0 ≤ t) (hx : x ∉ Icc (0:ℝ) 1) (s L : ℕ) :
    blockJump s L t x = 0 := by
  have hz (m : ℕ) : Z m t x = 0 :=
    le_antisymm (not_lt.mp (fun h => hx (Z_pos_subset m ht h))) (Z_nonneg m t x)
  simp [blockJump, hz]

/-- The jump-tail spatial average is unchanged by extending the integration
from the normalized hull to the full real line. -/
theorem integral_blockJumpTail_hull {t : ℝ} (ht : 0 ≤ t) (s L : ℕ) (cut : ℝ) :
    (∫ x in Icc (0:ℝ) 1, blockJumpTail s L cut t x) =
      ∫ x : ℝ, blockJumpTail s L cut t x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [blockJumpTail, jump_zero_off_hull ht hx]

/-- Likewise for the third absolute moment of the signed jump. -/
theorem integral_blockJumpThird_hull {t : ℝ} (ht : 0 ≤ t) (s L : ℕ) :
    (∫ x in Icc (0:ℝ) 1, |blockJump s L t x|^3) =
      ∫ x : ℝ, |blockJump s L t x|^3 := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [jump_zero_off_hull ht hx]

private def ShellBounded (F : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun z : ℝ × ℝ => F z.1 z.2) ∧ ∃ C : ℝ, ∀ t x, |F t x| ≤ C

private theorem ShellBounded.spatial {F : ℝ → ℝ → ℝ} (hF : ShellBounded F) (t : ℝ) :
    IntegrableOn (F t) (Icc (0:ℝ) 1) := by
  obtain ⟨hm, C, hC⟩ := hF
  have hm' : Measurable (F t) := hm.comp (measurable_const.prodMk measurable_id)
  exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hm'.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hC t x))

private theorem ShellBounded.angular {F : ℝ → ℝ → ℝ} (hF : ShellBounded F) {a : ℝ} (_ha : 0 < a) :
    IntervalIntegrable (fun t => ∫ x in Icc (0:ℝ) 1, F t x) volume (1/2+a) (1/2+2*a) := by
  obtain ⟨hm, C, hC⟩ := hF
  have hca : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have ham : Measurable (fun t => ∫ x in Icc (0:ℝ) 1, F t x) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  apply (intervalIntegrable_const (c := C)).mono_fun' ham.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  have hci : IntegrableOn (fun _ : ℝ => C) (Icc (0:ℝ) 1) :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    _ ≤ ∫ x in Icc (0:ℝ) 1, |F t x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc (0:ℝ) 1, C := integral_mono
      ((ShellBounded.spatial ⟨hm, C, hC⟩ t).abs) hci (hC t)
    _ = C := by rw [setIntegral_const, Real.volume_real_Icc]; simp

private theorem ShellBounded.const_mul {F : ℝ → ℝ → ℝ} (hF : ShellBounded F)
    (b : ℝ) : ShellBounded (fun t x => b * F t x) := by
  obtain ⟨hm, C, hC⟩ := hF
  refine ⟨measurable_const.mul hm, |b| * C, fun t x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC t x) (abs_nonneg _)

private theorem ShellBounded.finsetSum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ i ∈ S, ShellBounded (F i)) : ShellBounded (fun t x => ∑ i ∈ S, F i t x) := by
  classical
  let B (i : ι) : ℝ := if hi : i ∈ S then ((hF i hi).2).choose else 0
  refine ⟨Finset.measurable_fun_sum S (fun i hi => (hF i hi).1), ∑ i ∈ S, B i, fun t x => ?_⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  simpa [B, hi] using ((hF i hi).2.choose_spec t x)

private theorem jumpShellMean_monotone {a : ℝ} (ha : 0 < a) {F G : ℝ → ℝ → ℝ}
    (hF : ShellBounded F) (hG : ShellBounded G) (h : ∀ t x, F t x ≤ G t x) :
    jumpShellMean a F ≤ jumpShellMean a G := by
  unfold jumpShellMean
  apply div_le_div_of_nonneg_right _ ha.le
  apply intervalIntegral.integral_mono_on (by linarith) (hF.angular ha) (hG.angular ha)
  intro t _
  exact integral_mono (hF.spatial t) (hG.spatial t) (h t)

private theorem jumpShellMean_mul (a b : ℝ) (F : ℝ → ℝ → ℝ) :
    jumpShellMean a (fun t x => b * F t x) = b*jumpShellMean a F := by
  unfold jumpShellMean
  simp only [integral_const_mul, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem jumpShellMean_sum {ι : Type*} (S : Finset ι) {a : ℝ} (ha : 0 < a)
    {F : ι → ℝ → ℝ → ℝ} (hF : ∀ i ∈ S, ShellBounded (F i)) :
    jumpShellMean a (fun t x => ∑ i ∈ S, F i t x) = ∑ i ∈ S, jumpShellMean a (F i) := by
  unfold jumpShellMean
  simp_rw [integral_finsetSum S (fun i hi => (hF i hi).spatial _)]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).angular ha), Finset.sum_div]

private theorem jump_measurable (s L : ℕ) :
    Measurable (fun z : ℝ × ℝ => blockJump s L z.1 z.2) :=
  (measurable_Z_joint (s+L)).sub (measurable_Z_joint s)

private theorem jump_bounded (s L : ℕ) (t x : ℝ) :
    |blockJump s L t x| ≤ (4 : ℝ)^(s+L) + 4^s := by
  unfold blockJump
  exact (abs_sub _ _).trans (add_le_add
    (by simpa [abs_of_nonneg (Z_nonneg _ _ _)] using Z_le_pow (s+L) t x)
    (by simpa [abs_of_nonneg (Z_nonneg _ _ _)] using Z_le_pow s t x))

private theorem jumpThird_bounded (s L : ℕ) :
    ShellBounded (fun t x => |blockJump s L t x|^3) := by
  refine ⟨(continuous_abs.measurable.comp (jump_measurable s L)).pow_const 3, ((4 : ℝ)^(s+L) + 4^s)^3, fun t x => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) (jump_bounded s L t x) 3

private theorem jumpTail_bounded (s L : ℕ) (cut : ℝ) :
    ShellBounded (blockJumpTail s L cut) := by
  refine ⟨Measurable.ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (jump_measurable s L)))
    ((jump_measurable s L).pow_const 2) measurable_const,
    ((4 : ℝ)^(s+L) + 4^s)^2, fun t x => ?_⟩
  unfold blockJumpTail
  split
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (blockJump s L t x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (jump_bounded s L t x) 2
  · rw [abs_zero]
    exact sq_nonneg _

private theorem jump_unfold_sum (s L : ℕ) (t x : ℝ) :
    blockJump s L t x = ∑ j ∈ Finset.range L, blockJump (s+j) 1 t x := by
  induction L with
  | zero => simp [blockJump]
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [blockJump, Nat.add_succ]
    ring

private theorem jump_tail_le_sum_third (s L : ℕ) {cut : ℝ} (hc : 0 < cut) (t x : ℝ) :
    blockJumpTail s L cut t x ≤ ((L : ℝ)^2/cut) * ∑ j ∈ Finset.range L,
      |blockJump (s+j) 1 t x|^3 := by
  let u := blockJump s L t x
  have hju : |u|^3 ≤ (L : ℝ)^2 * ∑ j ∈ Finset.range L, |blockJump (s+j) 1 t x|^3 := by
    dsimp [u]
    rw [jump_unfold_sum s L t x]
    apply (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 3).trans
    simpa using
      (pow_sum_le_card_mul_sum_pow (s := Finset.range L)
        (f := fun j => |blockJump (s+j) 1 t x|) (fun j _ => abs_nonneg _) 2)
  have htail : blockJumpTail s L cut t x ≤ |u|^3/cut := by
    unfold blockJumpTail
    change (if cut < |u| then u^2 else 0) ≤ |u|^3/cut
    split
    · rename_i hu
      apply (le_div_iff₀ hc).mpr
      rw [← sq_abs u, pow_succ]
      exact mul_le_mul_of_nonneg_left hu.le (sq_nonneg _)
    · positivity
  exact htail.trans (by simpa only [mul_div_right_comm] using (div_le_div_of_nonneg_right hju hc.le))

theorem intervalIntegrable_blockJumpTail_hull (s L : ℕ) {a : ℝ} (ha : 0 < a) (cut : ℝ) :
    IntervalIntegrable (fun t => ∫ x in Icc (0:ℝ) 1, blockJumpTail s L cut t x)
      volume (1/2+a) (1/2+2*a) :=
  (jumpTail_bounded s L cut).angular ha

theorem jumpShellMean_tail_le_sum_third (s L : ℕ) {a cut : ℝ}
    (ha : 0 < a) (hc : 0 < cut) :
    jumpShellMean a (blockJumpTail s L cut) ≤
      ((L : ℝ)^2/cut) * ∑ j ∈ Finset.range L, jumpShellMean a (fun t x => |blockJump (s+j) 1 t x|^3) := by
  have hb (j : ℕ) := jumpThird_bounded (s+j) 1
  have h := jumpShellMean_monotone ha (jumpTail_bounded s L cut)
    ((ShellBounded.finsetSum (Finset.range L) (fun j _ => hb j)).const_mul _)
    (jump_tail_le_sum_third s L hc)
  simpa only [jumpShellMean_mul, jumpShellMean_sum _ ha (fun j _ => hb j)] using h

/-- A uniform one-step third moment supplies the truncation estimate over
all disjoint full blocks. An incomplete block is excluded by the range. -/
theorem sum_blockJumpTail_le_of_stepThird {n L : ℕ} {a ε C : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ∀ i < n, jumpShellMean a (fun t x => |blockJump i 1 t x|^3) ≤ C*(a+(i : ℝ)*a^3)) :
    (∑ j ∈ Finset.range (n/L), jumpShellMean a (blockJumpTail (j*L) L (ε*(n : ℝ)*a))) /
      ((n : ℝ)*a) ≤ (C/ε)*(L : ℝ)^2*(1/((n : ℝ)*a)+a) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < ε*(n : ℝ)*a := by positivity
  let B := C*(a+(n : ℝ)*a^3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let Q := (L : ℝ)^2/(ε*(n : ℝ)*a)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcount : ((n/L : ℕ) : ℝ)*(L : ℝ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n L
  have hstep (j : ℕ) (hj : j ∈ Finset.range (n/L)) (i : ℕ) (hi : i ∈ Finset.range L) :
      jumpShellMean a (fun t x => |blockJump (j*L+i) 1 t x|^3) ≤ B := by
    have hj' : j+1 ≤ n/L := Finset.mem_range.mp hj
    have hi' : i < L := Finset.mem_range.mp hi
    have hk : j*L+i < n := by
      calc
        _ < (j+1)*L := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (n/L)*L := Nat.mul_le_mul_right _ hj'
        _ ≤ _ := Nat.div_mul_le_self _ _
    apply (h _ hk).trans
    have hkc : ((j*L+i : ℕ) : ℝ) ≤ n := by exact_mod_cast hk.le
    dsimp [B]
    gcongr
  have hblock (j : ℕ) (hj : j ∈ Finset.range (n/L)) :
      jumpShellMean a (blockJumpTail (j*L) L (ε*(n : ℝ)*a)) ≤ Q*((L : ℝ)*B) := by
    apply (jumpShellMean_tail_le_sum_third (j*L) L ha hc).trans
    apply mul_le_mul_of_nonneg_left _ hQ
    calc
      _ ≤ ∑ i ∈ Finset.range L, B := Finset.sum_le_sum (hstep j hj)
      _ = _ := by simp
  apply (div_le_iff₀ (mul_pos hn' ha)).mpr
  calc
    _ ≤ ∑ j ∈ Finset.range (n/L), Q*((L : ℝ)*B) := Finset.sum_le_sum hblock
    _ = Q*(((n/L : ℕ) : ℝ)*(L : ℝ))*B := by simp; ring
    _ ≤ Q*(n : ℝ)*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hQ) hB
    _ = _ := by dsimp [Q, B]; field_simp

end Favard
