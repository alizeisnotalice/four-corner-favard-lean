import Favard.SupportFlatLoss

/-! Uniform discrepancy for the true survival sets, including arbitrary residual depths. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

theorem hit_zero_eq_one {t : ℝ} (ht : 0 ≤ t) : hit t 0 = 1 := by
  rw [← depthSupport_length 0 ht]
  have he : depthSupport 0 t = Set.Icc (0:ℝ) 1 := by
    ext x
    change 0 < Z 0 t x ↔ _
    by_cases h : x ∈ Icc (0:ℝ) 1 <;> simp [Z,h]
  rw [he,Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private theorem loss_over_window {P : ℕ → ℝ} (hmono : Antitone P) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (hdrop : ∀ l < n, P l - P (l+1) ≤ c*P l) (j d : ℕ) (hjd : j+d ≤ n) :
    P j - P (j+d) ≤ d*c*P j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hdrop (j+d) (by omega)
    have h3 := mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right j d)) hc
    push_cast
    rw [Nat.add_succ]
    linarith only [h1,h2,h3]

private theorem relative_drop {P : ℕ → ℝ} (hmono : Antitone P) (hn : ∀ j, 0 ≤ P j)
    {p : ℝ} (hp : 0 ≤ p) (m : ℕ) (hsmall : 12*m*p ≤ 1)
    (hdel : ∀ n, P n - P (n+1) ≤ 3*p*P (n-m)) (n : ℕ) :
    P n - P (n+1) ≤ 6*p*P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let j := n-m
    let d := n-j
    have hd : d ≤ m := by dsimp [d,j]; omega
    have he : j+d = n := by dsimp [d,j]; omega
    have h1 := loss_over_window hmono (by positivity : 0 ≤ 6*p) n ih j d he.le
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (d:ℝ) ≤ m) (mul_nonneg hp (hn j))
    have h3 := mul_le_mul_of_nonneg_right hsmall (hn j)
    have h4 : P j ≤ 2*P n := by linarith only [h1,h2,h3]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3*p)
    linarith only [hdel n,h5]

theorem hit_relative_drop {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) (m : ℕ)
    (hscale : ((4:ℝ)^m)⁻¹ ≤ tilt t) (hsmall : 12*m*tilt t ≤ 1) (n : ℕ) :
    hit t n - hit t (n+1) ≤ 6*tilt t*hit t n := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  apply relative_drop (hit_antitone ht) (hit_nonneg ht) hp m hsmall _ n
  intro l
  by_cases h : m ≤ l
  · have he := Nat.sub_add_cancel h
    have h1 := hit_drop_le_prefix (l-m) m hl hu
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right hscale (hit_nonneg ht (l-m))
    linarith only [h1,h2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),hit_zero_eq_one ht]
    linarith only [hit_drop_le_tilt l hl hu,hp]

/-- Uniform control of the cost of discarding the most recent m generations. -/
theorem hit_window_loss {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) (m : ℕ)
    (hscale : ((4:ℝ)^m)⁻¹ ≤ tilt t) (hsmall : 12*m*tilt t ≤ 1) (n : ℕ) :
    hit t (n-m) ≤ 2*hit t n ∧
      hit t (n-m)-hit t n ≤ 12*m*tilt t*hit t n := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  let j := n-m
  let d := n-j
  have hd : d ≤ m := by dsimp [d,j]; omega
  have he : j+d = n := by dsimp [d,j]; omega
  have h1 := loss_over_window (hit_antitone ht) (by positivity : 0 ≤ 6*tilt t) n
    (fun l _ => hit_relative_drop hl hu m hscale hsmall l) j d he.le
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (d:ℝ) ≤ m)
    (mul_nonneg hp (hit_nonneg ht j))
  have h3 := mul_le_mul_of_nonneg_right hsmall (hit_nonneg ht j)
  have h4 : hit t j ≤ 2*hit t n := by linarith only [h1,h2,h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ m*tilt t by positivity)
  exact ⟨h4,by linarith only [h1,h2,h5]⟩

private theorem support_upper_interval {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) (m : ℕ)
    (hm : 1 ≤ m) (hscale : ((4:ℝ)^m)⁻¹ ≤ tilt t) (hsmall : 12*m*tilt t ≤ 1)
    (n : ℕ) {u v : ℝ} (huv : u ≤ v) (hw : v-u ≤ 1) :
    volume.real (depthSupport n t ∩ Icc u v) ≤ (v-u)*hit t n + 20*m*tilt t*hit t n := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  let j := n-m
  let P := hit t n
  let Q := hit t j
  obtain ⟨hQ,hgap⟩ := hit_window_loss hl hu m hscale hsmall n
  change Q ≤ 2*P at hQ
  change Q-P ≤ 12*m*tilt t*P at hgap
  have hmono : P ≤ Q := hit_antitone ht (Nat.sub_le ..)
  have hraw : volume.real (depthSupport n t ∩ Icc u v) ≤ (v-u+4*tilt t)*Q := by
    by_cases hm' : m ≤ n
    · have he := Nat.sub_add_cancel hm'
      have h1 := depthSupport_mesh (n-m) m hl.le huv
      rw [he] at h1
      have h2 := mul_le_mul_of_nonneg_right hscale (hit_nonneg ht (n-m))
      dsimp [Q,j]; linarith only [h1,h2]
    · have hQ' : Q = 1 := by
        dsimp [Q,j]; rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm'),hit_zero_eq_one ht]
      rw [hQ',mul_one]
      have h2 := measureReal_mono (μ:=volume) (inter_subset_right (s:=depthSupport n t)
        (t:=Icc u v)) measure_Icc_lt_top.ne
      rw [Real.volume_real_Icc_of_le huv] at h2
      linarith only [h2,hp]
  have h1 := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hmono)
  have h2 := mul_le_mul_of_nonneg_left hQ hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h3 := mul_le_mul_of_nonneg_right hm' (mul_nonneg hp (hit_nonneg ht n))
  change _ ≤ (v-u)*P + 20*m*tilt t*P
  linarith only [hraw,hgap,h1,h2,h3]

/-- Interval discrepancy for all subintervals of [0,1] from the perturbed mesh
and the relative one-step loss. The same constants work at every depth. -/
theorem support_interval_discrepancy_scale {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) (m : ℕ)
    (hm : 1 ≤ m) (hscale : ((4:ℝ)^m)⁻¹ ≤ tilt t) (hsmall : 12*m*tilt t ≤ 1)
    (n : ℕ) {u v : ℝ} (hu' : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |volume.real (depthSupport n t ∩ Icc u v) - hit t n*(v-u)| ≤ 40*m*tilt t*hit t n := by
  let S := depthSupport n t
  have ht : 0 ≤ t := by linarith
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  have he : S ⊆ ((S ∩ Icc 0 u) ∪ (S ∩ Icc u v)) ∪ (S ∩ Icc v 1) := by
    intro x hx
    have hh := Z_pos_subset n ht hx
    rcases le_total x u with h | h
    · exact Or.inl (Or.inl ⟨hx,hh.1,h⟩)
    · rcases le_total x v with h' | h'
      · exact Or.inl (Or.inr ⟨hx,h,h'⟩)
      · exact Or.inr ⟨hx,h',hh.2⟩
  have hfin : volume (((S ∩ Icc 0 u) ∪ (S ∩ Icc u v)) ∪ (S ∩ Icc v 1)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (union_subset (union_subset inter_subset_left inter_subset_left)
      inter_subset_left)) (depthSupport_lt_top n ht)).ne
  have htotal := (measureReal_mono (μ:=volume) he hfin).trans (measureReal_union_le _ _)
  have hpair := measureReal_union_le (μ:=volume) (S ∩ Icc 0 u) (S ∩ Icc u v)
  change volume.real (depthSupport n t) ≤ _ at htotal
  rw [depthSupport_length _ ht] at htotal
  have hb1 := support_upper_interval hl hu m hm hscale hsmall n hu' (by linarith : u-0 ≤ 1)
  have hb2 := support_upper_interval hl hu m hm hscale hsmall n hv (by linarith : 1-v ≤ 1)
  have hb3 := support_upper_interval hl hu m hm hscale hsmall n huv (by linarith)
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp) (hit_nonneg ht n)
  dsimp [S] at hpair htotal
  rw [abs_le]
  constructor <;> linarith only [htotal,hpair,hb1,hb2,hb3,hn]

private theorem choose_flat_scale {p : ℝ} (hp : 0 < p) (hsmall : p ≤ 1/64) :
    ∃ m : ℕ, 1 ≤ m ∧ ((4:ℝ)^m)⁻¹ ≤ p ∧ 12*m*p ≤ 1 ∧ (m:ℝ) ≤ 2*Real.log (1/p) := by
  have hx : (64:ℝ) ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1/p) (by norm_num : (1:ℝ) < 4)
  have hj : 3 ≤ j := by
    by_contra! hj
    rw [one_div] at hx
    interval_cases j <;> norm_num at hhi <;> linarith
  have hj' : (j:ℝ) ≥ 3 := by exact_mod_cast hj
  have hlin (s : ℕ) : 12*((s:ℝ)+3+1) ≤ (4:ℝ)^(s+3) := by
    induction s with
    | zero => norm_num
    | succ s ih =>
      rw [Nat.succ_add, pow_succ, Nat.cast_succ]
      linarith only [ih, Nat.cast_nonneg (α:=ℝ) s]
  have hpwr : 12*((j:ℝ)+1) ≤ (4:ℝ)^j := by
    obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le hj
    rw [he, Nat.add_comm]
    push_cast
    exact hlin s
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have hjlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow] at hjlog
  refine ⟨j+1, by omega, ?_, ?_, ?_⟩
  · have hmul := (div_lt_iff₀ hp).mp hhi
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [hmul]
  · rw [Nat.cast_add_one]
    exact (le_div_iff₀ hp).mp (hpwr.trans hlo)
  · push_cast
    linarith only [hjlog, mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg (α:=ℝ) j), hj']

/-- The relative one-step estimate in the split argument holds for every generation. -/
theorem hit_drop_le_six_tilt {t : ℝ} (hl : 1/2 < t) (hsmall : tilt t ≤ 1/64) (n : ℕ) :
    hit t n - hit t (n+1) ≤ 6*tilt t*hit t n := by
  have hden : 0 < 1+t := by linarith
  have hu : t ≤ 1 := by
    have h := (div_le_iff₀ hden).mp hsmall
    linarith only [h]
  obtain ⟨m,_,hc,hs,_⟩ := choose_flat_scale (div_pos (sub_pos.mpr hl) hden) hsmall
  exact hit_relative_drop hl hu m hc hs n

/-- Uniform interval discrepancy (3), with an absolute constant and no flatness input.
The normalized tilt p ranges over 0 < p ≤ 1/64, and n has no upper bound. -/
theorem support_interval_discrepancy {t : ℝ} (hl : 1/2 < t) (hsmall : tilt t ≤ 1/64)
    (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |volume.real (depthSupport n t ∩ Icc u v) - hit t n*(v-u)| ≤
      80*tilt t*Real.log (1/tilt t)*hit t n := by
  have hden : 0 < 1+t := by linarith
  have ht : t ≤ 1 := by
    have h := (div_le_iff₀ hden).mp hsmall
    linarith only [h]
  have hp : 0 < tilt t := div_pos (sub_pos.mpr hl) hden
  obtain ⟨m,hm,hc,hs,hm'⟩ := choose_flat_scale hp hsmall
  refine (support_interval_discrepancy_scale hl ht m hm hc hs n hu huv hv).trans ?_
  have hh := mul_le_mul_of_nonneg_right hm' (mul_nonneg hp.le (hit_nonneg (by linarith : 0 ≤ t) n))
  linarith only [hh]

theorem supportTailFlat_tilt {t : ℝ} (hl : 1/2 < t) (hsmall : tilt t ≤ 1/64) (r : ℕ) :
    SupportTailFlat r t (80*tilt t*Real.log (1/tilt t)*hit t r) :=
  fun _ hu => support_interval_discrepancy hl hsmall r hu.1 hu.2 le_rfl

/-- Unconditional support transfer (4), with C' = 160 in the small tilt range. -/
theorem hit_le_survivalTransform {r : ℕ} {t v : ℝ} (k : ℕ)
    (hl : 1/2 < t) (hsmall : tilt t ≤ 1/64) (hv : 0 < v) (hv' : v ≤ 1) :
    hit t (r+k) ≤ min (hit t r) (survivalTransform k t v +
      hit t r * (survivalTransform k t v / v + 160*tilt t*Real.log (1/tilt t))) := by
  have ht : 0 ≤ t := by linarith
  have hp : 0 < tilt t := div_pos (sub_pos.mpr hl) (by linarith)
  have hlog := Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith : 1 * tilt t ≤ 1))
  have h := hit_le_survivalTransform_of_flat k ht hv hv'
    (mul_nonneg (mul_nonneg (by positivity) hlog) (hit_nonneg ht r)) (supportTailFlat_tilt hl hsmall r)
  convert h using 2
  ring

end Favard
