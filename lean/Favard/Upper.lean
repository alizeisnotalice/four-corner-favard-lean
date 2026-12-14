import Favard.ShellTel
import Favard.Shell
import Favard.Geometry

/-! Summing the dyadic shell estimate suffices for the upper order bound.
The shifted factor m + 1 covers the last reflected band at stage zero. -/

noncomputable section
open Filter Set MeasureTheory
namespace Favard

private theorem abs_weight_le_one (x : ℝ) : |weight x| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by norm_num)

private theorem direct_bound (l : ℕ) (t : ℝ) (_ : t ∈ Icc (1 / 2 : ℝ) 1) :
    |directWeight l t| ≤ 1 :=
  abs_weight_le_one _

private theorem reflected_bound (l : ℕ) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    |reflectedWeight l t| ≤ 1 := by
  have hd : 1 ≤ 8 * t ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 3
    linarith
  unfold reflectedWeight
  rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ 8 * t ^ 3)]
  exact (div_le_one (by linarith)).mpr ((abs_weight_le_one _).trans hd)

private theorem segment_bound (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, |f t| ≤ 1) :
    |∫ t in a..b, slopeLength n t * f t| ≤ 2 * (b - a) := by
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  intro t ht
  have h₀ := ha.trans ht.1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (slopeLength_pos n t)]
  exact (mul_le_of_le_one_right (slopeLength_pos n t).le (hf t ⟨ht.1.le, ht.2⟩)).trans
    ((slopeLength_le n h₀).trans (by linarith [ht.2]))

private theorem unit_band_bound (n : ℕ) {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |f t| ≤ 1) :
    |band n f| ≤ 1 := by
  exact (segment_bound n (by norm_num) (by norm_num) le_rfl hf).trans (by norm_num)

private theorem abs_band_le_band_one (n : ℕ) (hc : Continuous (slopeLength n))
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |f t| ≤ 1) :
    |band n f| ≤ band n (fun _ => 1) := by
  unfold band
  simp only [mul_one, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hc.intervalIntegrable _ _)
  apply Eventually.of_forall
  intro t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (slopeLength_pos n t)]
  exact mul_le_of_le_one_right (slopeLength_pos n t).le (hf t ⟨ht.1.le, ht.2⟩)

private theorem remainder_bound (n : ℕ) :
    |foldRemainder n| ≤ 24 * (1 / 4 : ℝ) ^ n := by
  have hi := segment_bound n (a := 0) (b := (1/4:ℝ)^n) le_rfl (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (f := weight) (fun t _ => abs_weight_le_one t)
  rw [sub_zero] at hi
  have hp : 4 / Real.pi ≤ 12 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  rw [foldRemainder, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
  exact (mul_le_mul hp hi (abs_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)

private lemma half_sum_le (m : ℕ) : (∑ k ∈ Finset.range m, (1/2 : ℝ)^k) ≤ 2 := by
  linarith only [geom_sum_mul (1/2 : ℝ) m, show 0 ≤ (1/2 : ℝ)^m by positivity]

private lemma sum_radius_le (m : ℕ) : (∑ k ∈ Finset.range m, radius k) ≤ 1 := by
  simp only [radius, pow_succ, ← Finset.sum_mul]
  linarith only [half_sum_le m]

private lemma half_le_log_two : 1/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma half_le_log_nat {n : ℕ} (hn : 2 ≤ n) : 1/2 ≤ Real.log n :=
  half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma band_one_upper {C : ℝ} (hC : 0 < C)
    (hu : ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, shell m k ≤ C * (1 + radius k * Real.log m))
    (hc : ∀ n, Continuous (slopeLength n)) {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * band m (fun _ => 1) ≤ 3 * C * Real.log m + 2 := by
  have hlog : 0 ≤ Real.log m := by linarith [half_le_log_nat hm]
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hfloor := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hfloor
  have hcount : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
    linarith only [hfloor, mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m))]
  have hs : (∑ k ∈ Finset.range (Nat.log 2 m), shell m k) ≤ 3 * C * Real.log m := by
    calc
      _ ≤ ∑ k ∈ Finset.range (Nat.log 2 m), C * (1 + radius k * Real.log m) :=
        Finset.sum_le_sum (fun k _ => hu m hm k)
      _ = C * ((Nat.log 2 m : ℝ) + (∑ k ∈ Finset.range (Nat.log 2 m), radius k) *
            Real.log m) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp
      _ ≤ C * (2 * Real.log m + 1 * Real.log m) :=
        mul_le_mul_of_nonneg_left (add_le_add hcount
          (mul_le_mul_of_nonneg_right (sum_radius_le _) hlog)) hC.le
      _ = _ := by ring
  have hr := shell_remainder hc slopeLength_pos (fun n _ ht => slopeLength_le n ht) m
  linarith only [hs, (abs_le.mp hr).2]

private lemma shifted_band_upper {C : ℝ} (hC : 0 < C)
    (hu : ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, shell m k ≤ C * (1 + radius k * Real.log m))
    (hc : ∀ n, Continuous (slopeLength n)) {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1/2 : ℝ) 1, |f t| ≤ 1) :
    ((m : ℝ) + 1) * |band m f| ≤ (3 * C + 6) * Real.log n := by
  have hnlog := half_le_log_nat hn
  have hone := unit_band_bound m hf
  by_cases hm : 2 ≤ m
  · have hlog := Real.log_le_log (show 0 < (m : ℝ) by exact_mod_cast (show 0 < m by omega))
      (show (m : ℝ) ≤ n by exact_mod_cast hmn)
    have hmain := (mul_le_mul_of_nonneg_left (abs_band_le_band_one m (hc m) hf)
      (Nat.cast_nonneg m)).trans (band_one_upper hC hu hc hm)
    linarith only [hmain, hone, hnlog, mul_le_mul_of_nonneg_left hlog hC.le]
  · have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    have hsmall := mul_le_mul (add_le_add_left hm' 1) hone (abs_nonneg _) (by norm_num)
    have hlog : 0 ≤ Real.log n := by linarith
    linarith only [hsmall, hnlog, mul_nonneg hC.le hlog]

private lemma linear_le_four_pow (l : ℕ) : (l : ℝ) + 1 ≤ 4 ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) l]

private lemma band_scale {n m l : ℕ} (h : n ≤ m + l + 1) {a B : ℝ} (ha : 0 ≤ a)
    (hB : ((m : ℝ) + 1) * a ≤ B) : (n : ℝ) * a ≤ 4 ^ l * B := by
  have h' : (n : ℝ) ≤ (m : ℝ) + l + 1 := by exact_mod_cast h
  calc
    _ ≤ (((l : ℝ) + 1) * ((m : ℝ) + 1)) * a := by
      apply mul_le_mul_of_nonneg_right _ ha
      linarith only [h', mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) m)]
    _ ≤ 4 ^ l * (((m : ℝ) + 1) * a) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (linear_le_four_pow l) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

private lemma fold_sum_upper {C : ℝ} (hC : 0 < C)
    (hu : ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, shell m k ≤ C * (1 + radius k * Real.log m))
    (hc : ∀ n, Continuous (slopeLength n)) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (∑ l ∈ Finset.range n, (1/8 : ℝ)^l * foldTerm n l) ≤
      4 * ((3 * C + 6) * Real.log n) := by
  let B := (3 * C + 6) * Real.log n
  have hlog : 0 ≤ Real.log n := by linarith only [half_le_log_nat hn]
  have hB : 0 ≤ B := by unfold B; positivity
  have hterm (l : ℕ) : (n : ℝ) * foldTerm n l ≤ 4 ^ l * (2 * B) := by
    have hd := band_scale (n := n) (m := n-l) (l := l) (by omega) (abs_nonneg _)
      (shifted_band_upper hC hu hc hn (by omega) (direct_bound l))
    have hr := band_scale (n := n) (m := n-l-1) (l := l) (by omega) (abs_nonneg _)
      (shifted_band_upper hC hu hc hn (by omega) (reflected_bound l))
    unfold foldTerm
    calc
      _ ≤ (n : ℝ) * (|band (n-l) (directWeight l)| + |band (n-l-1) (reflectedWeight l)|) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) (Nat.cast_nonneg _)
      _ ≤ 4 ^ l * B + 4 ^ l * B := by rw [mul_add]; exact add_le_add hd hr
      _ = _ := by ring
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range n, (1/2 : ℝ)^l * (2 * B) := by
      refine Finset.sum_le_sum ?_
      intro l _
      calc
        _ = (1/8 : ℝ)^l * ((n : ℝ) * foldTerm n l) := by ring
        _ ≤ (1/8 : ℝ)^l * (4 ^ l * (2 * B)) :=
          mul_le_mul_of_nonneg_left (hterm l) (by positivity)
        _ = (1/2 : ℝ)^l * (2 * B) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
    _ = (∑ l ∈ Finset.range n, (1/2 : ℝ)^l) * (2 * B) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (2 * B) := mul_le_mul_of_nonneg_right (half_sum_le n) (by positivity)
    _ = 4 * ((3 * C + 6) * Real.log n) := by unfold B; ring

private lemma scaled_remainder_upper {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * foldRemainder n ≤ 48 * Real.log n := by
  calc
    _ ≤ (n : ℝ) * (24 * (1/4 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (remainder_bound n)) (Nat.cast_nonneg n)
    _ ≤ 4 ^ n * (24 * (1/4 : ℝ)^n) :=
      mul_le_mul_of_nonneg_right (by linarith only [linear_le_four_pow n]) (by positivity)
    _ = 24 := by
      rw [mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ _ := by linarith only [half_le_log_nat hn]

/-- The uniform shell upper estimate alone supplies the upper order bound
once continuity and the finite folding identity are available. -/
theorem upper_of_shellUpper (h : shellUpper) (hc : ∀ n, Continuous (slopeLength n))
    (hf : ∀ n, favardLength n = 4 / Real.pi *
      (∑ l ∈ Finset.range n, (1/8 : ℝ)^l * foldTerm n l) + foldRemainder n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → favardLength n ≤ C * Real.log n / n := by
  obtain ⟨C, hC, hu⟩ := h
  refine ⟨4 / Real.pi * (4 * (3 * C + 6)) + 48, by positivity, ?_⟩
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀' hnpos).mpr
  rw [hf, mul_add, mul_left_comm (n : ℝ) (4 / Real.pi)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (fold_sum_upper hC hu hc hn)
    (by positivity : 0 ≤ 4 / Real.pi)) (scaled_remainder_upper hn)).trans (by ring_nf; exact le_rfl)

end Favard
