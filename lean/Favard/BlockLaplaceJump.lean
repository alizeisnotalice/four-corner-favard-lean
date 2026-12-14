import Favard.BlockLaplaceInputs
import Favard.JumpMomentWindow

/-! Third moments of the signed one-step changes imply the jump control
on any Laplace mesh with at most logarithmic-squared block widths. -/

noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

private def meshWidth {n : ℕ} (B : LaplaceBlockMesh n) (i : ℕ) : ℕ :=
  B.cut (i+1) - B.cut i

private theorem cut_add_width {n : ℕ} (B : LaplaceBlockMesh n) (i : ℕ) :
    B.cut i + meshWidth B i = B.cut (i+1) := by
  exact Nat.add_sub_of_le (B.mono (Nat.le_succ i))

private theorem sum_meshWidth {n : ℕ} (B : LaplaceBlockMesh n) :
    (∑ i ∈ range B.count, (meshWidth B i : ℝ)) = n := by
  have hcast (i : ℕ) : (meshWidth B i : ℝ) = (B.cut (i+1) : ℝ) - B.cut i :=
    Nat.cast_sub (B.mono (Nat.le_succ i))
  simp_rw [hcast]
  rw [sum_range_sub (fun i => (B.cut i : ℝ)) B.count, B.start_eq, B.end_eq]
  simp

private theorem sum_meshJumpTail_le_of_stepThird {n L : ℕ} (B : LaplaceBlockMesh n)
    (hL : ∀ i < B.count, meshWidth B i ≤ L) {a τ C : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hτ : 0 < τ) (hC : 0 ≤ C)
    (h : ∀ j < n, jumpShellMean a (fun t x => |blockJump j 1 t x|^3) ≤ C*(a+(j : ℝ)*a^3)) :
    (∑ i ∈ range B.count, jumpShellMean a
      (blockJumpTail (B.cut i) (meshWidth B i) (τ*((n : ℝ)*a)))) / ((n : ℝ)*a) ≤
      (C/τ)*(L : ℝ)^2*(1/((n : ℝ)*a)+a) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let T := τ*((n : ℝ)*a)
  have hT : 0 < T := by dsimp [T]; positivity
  let M := C*(a+(n : ℝ)*a^3)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hi (i : ℕ) (hi' : i ∈ range B.count) :
      jumpShellMean a (blockJumpTail (B.cut i) (meshWidth B i) T) ≤
        (L : ℝ)^2/T*((meshWidth B i : ℝ)*M) := by
    apply (jumpShellMean_tail_le_sum_third (B.cut i) (meshWidth B i) ha hT).trans
    have hw : (meshWidth B i : ℝ) ≤ L := by exact_mod_cast hL i (mem_range.mp hi')
    have hsum : (∑ j ∈ range (meshWidth B i),
        jumpShellMean a (fun t x => |blockJump (B.cut i+j) 1 t x|^3)) ≤ (meshWidth B i : ℝ)*M := by
      calc
        _ ≤ ∑ j ∈ range (meshWidth B i), M := by
          apply sum_le_sum
          intro j hj
          have hcut : B.cut (i+1) ≤ B.cut B.count :=
            B.mono (Nat.succ_le_of_lt (mem_range.mp hi'))
          have hjn : B.cut i + j < n := by
            calc
              _ < B.cut i + meshWidth B i := Nat.add_lt_add_left (mem_range.mp hj) _
              _ = B.cut (i+1) := cut_add_width B i
              _ ≤ B.cut B.count := hcut
              _ = n := B.end_eq
          apply (h _ hjn).trans
          have hjc : ((B.cut i + j : ℕ) : ℝ) ≤ n := by exact_mod_cast hjn.le
          dsimp [M]
          gcongr
        _ = _ := by simp
    calc
      _ ≤ (meshWidth B i : ℝ)^2/T*((meshWidth B i : ℝ)*M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by gcongr
  apply (div_le_iff₀ (mul_pos hn' ha)).mpr
  calc
    _ ≤ ∑ i ∈ range B.count, (L : ℝ)^2/T*((meshWidth B i : ℝ)*M) := sum_le_sum hi
    _ = (L : ℝ)^2/T*(n : ℝ)*M := by rw [← mul_sum, ← sum_mul, sum_meshWidth, mul_assoc]
    _ = _ := by dsimp [T, M]; field_simp

private theorem blockTailSquare_eq_hull {n : ℕ} (B : LaplaceBlockMesh n) (i : ℕ)
    (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    blockTailSquare (B.cut (i+1)) (B.cut i) T t =
      ∫ x in Icc (0:ℝ) 1, blockJumpTail (B.cut i) (meshWidth B i) T t x := by
  rw [integral_blockJumpTail_hull ht]
  simp only [blockTailSquare, blockJumpTail, blockJump, blockMultiplicityChange, cut_add_width]
  rfl

/-- All mesh blocks satisfy the truncation bound, including any shorter last
block and repeated cuts. The only mesh restriction is the eventual maximum
block size in levels. -/
theorem blockMeshJumpControl_of_shellStepThirdMoment
    {B : (n : ℕ) → ℝ → LaplaceBlockMesh n} (h : shellStepThirdMoment)
    (hL : ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, ∀ i < (B n a).count,
      (B n a).cut (i+1) - (B n a).cut i ≤ logarithmicBlockLength n) :
    blockMeshJumpControl B := by
  intro A hA γ hγ hγ' τ hτ η hη
  obtain ⟨C, hC, hstep⟩ := h γ hγ hγ'
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrat := (isLittleO_log_rpow_rpow_atTop 4 hγ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := (2*A)^2*(8*(C/τ))
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), hlog.eventually_ge_atTop 1,
    hrat.eventually_lt_const (show 0 < η/K by positivity), hstep, hL] with n hn hnlog hnlim hstepn hLn
  change 1 ≤ Real.log n at hnlog
  change (Real.log n)^(4:ℝ)/(n:ℝ)^γ < η/K at hnlim
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hnlim
  intro k a hal hau
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := (Real.rpow_pos_of_pos hn' _).trans_le hal
  let S := B n a
  let T := τ*((n : ℝ)*a)
  let Q := 2*A/((n : ℝ)*a)
  let F := fun i (t : ℝ) => ∫ x in Icc (0:ℝ) 1, blockJumpTail (S.cut i) (meshWidth S i) T t x
  let g := fun t => Q^2 * ∑ i ∈ range S.count, F i t
  have hi (i : ℕ) : IntervalIntegrable (F i) volume (1/2+a) (1/2+2*a) :=
    intervalIntegrable_blockJumpTail_hull (S.cut i) (meshWidth S i) ha T
  have hgi : IntervalIntegrable g volume (1/2+a) (1/2+2*a) := by
    simpa only [g, Finset.sum_apply] using
      (IntervalIntegrable.sum (range S.count) (fun i _ => hi i)).const_mul (Q^2)
  refine ⟨g, hgi, ?_, ?_⟩
  · intro t ht
    have ht' : 0 ≤ t := by linarith [ht.1]
    change S.tailSum Q T t ≤ g t
    simp only [LaplaceBlockMesh.tailSum, g, mul_sum, F, blockTailSquare_eq_hull _ _ _ ht', le_refl]
  have hid : (n : ℝ)*(n : ℝ)^(-1+γ) = (n : ℝ)^γ := by
    calc
      (n : ℝ)*(n : ℝ)^(-1+γ) = (n : ℝ)^(1:ℝ)*(n : ℝ)^(-1+γ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hInv : 1/((n : ℝ)*a) ≤ (n : ℝ)^(-γ) := by
    rw [Real.rpow_neg hn'.le, ← one_div]
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _)
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hal hn'.le
  have hsum : 1/((n : ℝ)*a)+a ≤ 2*(n : ℝ)^(-γ) := by linarith
  let J := ∑ i ∈ range S.count, jumpShellMean a (blockJumpTail (S.cut i) (meshWidth S i) T)
  change (n : ℝ)*(∫ t in (1/2+a)..(1/2+2*a), g t) ≤ η
  calc
    _ = (2*A)^2*(J/((n : ℝ)*a)) := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hi i)]
      dsimp [J, F, jumpShellMean]
      rw [← sum_div]
      dsimp [Q]
      field_simp
    _ ≤ (2*A)^2*((C/τ)*(logarithmicBlockLength n : ℝ)^2*(1/((n : ℝ)*a)+a)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_meshJumpTail_le_of_stepThird S (hLn a) hn ha hτ hC.le (hstepn a hal hau)
    _ ≤ (2*A)^2*((C/τ)*(4*(Real.log n)^4)*(2*(n : ℝ)^(-γ))) := by
      gcongr
      exact logarithmicBlockLength_sq_le n hnlog
    _ = K*((Real.log n)^4/(n : ℝ)^γ) := by rw [Real.rpow_neg hn'.le]; dsimp [K]; ring
    _ ≤ η := by simpa only [mul_comm] using ((lt_div_iff₀ hK).mp hnlim).le

/-- Blocks of length `max 1 (logarithmicBlockLength n)`, except that the
last block ends at `n`. When the division is exact the last cut is repeated. -/
def logarithmicLaplaceBlockMesh (n : ℕ) : LaplaceBlockMesh n := by
  let L := max 1 (logarithmicBlockLength n)
  have hL : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨n/L+1, fun i => min (i*L) n,
    fun _ _ hij => min_le_min (Nat.mul_le_mul_right L hij) (le_refl n), by simp, ?_⟩
  apply min_eq_right
  rw [Nat.add_mul, one_mul]
  have hm := Nat.mod_lt n hL
  have he := Nat.div_add_mod' n L
  omega

theorem logarithmicLaplaceBlockMesh_width_le (n i : ℕ) :
    (logarithmicLaplaceBlockMesh n).cut (i+1) - (logarithmicLaplaceBlockMesh n).cut i ≤
      max 1 (logarithmicBlockLength n) := by
  let L := max 1 (logarithmicBlockLength n)
  change min ((i+1)*L) n - min (i*L) n ≤ L
  by_cases hi : i*L ≤ n
  · rw [min_eq_left hi, Nat.add_mul, one_mul]
    exact (Nat.sub_le_iff_le_add').mpr (min_le_left _ _)
  · rw [min_eq_right (le_of_not_ge hi), Nat.sub_eq_zero_of_le (min_le_right _ _)]
    exact Nat.zero_le _

/-- The concrete logarithmic mesh obeys the actual block Laplace jump test. -/
theorem blockMeshJumpControl_logarithmic_of_shellStepThirdMoment (h : shellStepThirdMoment) :
    blockMeshJumpControl (fun n _ => logarithmicLaplaceBlockMesh n) := by
  apply blockMeshJumpControl_of_shellStepThirdMoment h
  filter_upwards [logarithmicBlockLength_eventually_pos] with n hn
  intro _ i _
  simpa only [max_eq_right (Nat.succ_le_of_lt hn)] using logarithmicLaplaceBlockMesh_width_le n i

end Favard
