import Favard.TilingInterval
/-! Two-sided order on a fixed neighborhood of the tiling slope. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

/-- Every fixed one-sided neighborhood of the tiling slope already carries
at least logarithmic order for the actual projection lengths. -/
theorem tiling_interval_lower {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 2 ≤ n →
      c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(1/2+b),slopeLength n t) := by
  obtain ⟨q,hq⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).eventually (gt_mem_nhds hb)).exists
  have hq' : radius q ≤ b := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : q ≤ q+1)).trans hq.le
  let N := 2^(2*q+2)
  let I := ∫ t in (1/2:ℝ)..(1/2+b),slopeLength N t
  have hI : 0 < I := intervalIntegral.integral_pos (by linarith) (continuous_slopeLength N).continuousOn
    (fun t _ => (slopeLength_pos N t).le) ⟨1/2,⟨le_rfl,by linarith⟩,slopeLength_pos N _⟩
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := min I (1/(6400*Real.log 2))
  refine ⟨c,lt_min hI (by positivity),?_⟩
  intro n hn
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  have hi (x y : ℝ) : IntervalIntegrable (slopeLength n) volume x y :=
    (continuous_slopeLength n).intervalIntegrable _ _
  let m := Nat.log 2 n
  by_cases h : m ≤ 2*q
  · have hnN : n ≤ N := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [m] at h; omega : Nat.log 2 n+1 ≤ 2*q+2))
    have hInt : I ≤ ∫ t in (1/2:ℝ)..(1/2+b),slopeLength n t :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_slopeLength N).intervalIntegrable _ _) (hi _ _)
        (fun t _ => projLength_antitone 1 t hnN)
    have hlogn := (Real.log_le_sub_one_of_pos (show 0<(n:ℝ) by exact_mod_cast (by omega : 0<n)))
    calc
      c*Real.log n ≤ I*Real.log n := mul_le_mul_of_nonneg_right (min_le_left _ _) hnlog
      _ ≤ I*(n:ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hlogn]) hI.le
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hInt (Nat.cast_nonneg n)
  · have hcount (k : ℕ) (hk : q+k ≤ m) :
        (k:ℝ)/1600 ≤ (n:ℝ)*(∫ t in (1/2+radius (q+k))..(1/2+radius q), slopeLength n t) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := shell_lower n (q+k) (by omega)
        unfold shell at hstep
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (1/2+radius (q+k))) (hi _ _),
          mul_add,Nat.cast_succ]
        rw [Nat.add_succ q k]
        linarith only [ih (by omega),hstep]
    have hm := hcount (m-q) (by omega)
    have hrad (k : ℕ) : 0<radius k := by unfold radius; positivity
    have hr : radius (q+(m-q)) ≤ radius q := by
      unfold radius; apply pow_le_pow_of_le_one (by norm_num) (by norm_num); omega
    have hcont := intervalIntegral.integral_mono_interval (μ:=volume)
      (show (1/2:ℝ) ≤ 1/2+radius (q+(m-q)) by linarith [hrad (q+(m-q))])
      (by linarith : 1/2+radius (q+(m-q)) ≤ 1/2+radius q) (by linarith : 1/2+radius q ≤ 1/2+b)
      (Eventually.of_forall (fun t => (slopeLength_pos n t).le)) (hi _ _)
    have hlarge : ((m:ℝ)+1) ≤ 2*((m-q:ℕ):ℝ) := by exact_mod_cast (by omega : m+1 ≤ 2*(m-q))
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hp : (n:ℝ) < 2^(m+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have hlog := (Real.log_lt_log hn' hp).le
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
    have hfinal : Real.log n/(6400*Real.log 2) ≤ (m-q:ℕ)/1600 := by
      rw [div_le_iff₀ (by positivity : 0<6400*Real.log 2)]
      linarith only [hlog,mul_le_mul_of_nonneg_right hlarge htwo.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m-q)) htwo.le]
    exact (mul_le_mul_of_nonneg_right (min_le_right I _) hnlog).trans
      ((by rw [one_div_mul_eq_div]; exact hfinal : 1/(6400*Real.log 2)*Real.log n ≤ (m-q:ℕ)/1600).trans
        (hm.trans (mul_le_mul_of_nonneg_left hcont (Nat.cast_nonneg n))))

theorem tiling_interval_two_sided : ∃ b c C : ℝ, 0 < b ∧ b ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(1/2+b),slopeLength n t) ∧
      (n:ℝ)*(∫ t in (1/2:ℝ)..(1/2+b),slopeLength n t) ≤ C*Real.log n := by
  obtain ⟨b,hb,hb',C,hC,hu⟩ := tiling_interval_order
  obtain ⟨c,hc,hl⟩ := tiling_interval_lower hb
  exact ⟨b,c,C,hb,hb',hc,hC,fun n hn => ⟨hl n hn,hu n hn⟩⟩
end Favard
