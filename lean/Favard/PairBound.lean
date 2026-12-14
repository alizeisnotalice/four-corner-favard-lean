import Favard.Pair

/-! A single reflected overlap on a slope shell. Its height is controlled by
the tile width and by the shell radius. Positive overlap also restricts the
slope to a short interval, since the two moving ends separate transversally. -/

noncomputable section
open MeasureTheory Set
namespace Favard

private theorem integral_area_bound {f : ℝ → ℝ} {x y L U H : ℝ}
    (hxy : x ≤ y) (hLU : L ≤ U) (hH : 0 ≤ H) (hf : ∀ t, 0 ≤ f t)
    (hs : ∀ t ∈ Icc x y, 0 < f t → t ∈ Icc L U ∧ f t ≤ H) :
    (∫ t in x..y, f t) ≤ (U - L) * H := by
  have hi : Integrable ((Icc L U).indicator (fun _ => H)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hn (t : ℝ) : 0 ≤ (Icc L U).indicator (fun _ => H) t := by
    simp only [Set.indicator]
    split <;> simp [hH]
  rw [intervalIntegral.integral_of_le hxy]
  calc
    _ ≤ ∫ t in Ioc x y, (Icc L U).indicator (fun _ => H) t := by
      refine setIntegral_mono_of_nonneg (fun t _ => hf t) ?_ hi.integrableOn
      intro t ht
      rcases le_or_gt (f t) 0 with h | h
      · exact h.trans (hn t)
      obtain ⟨ht', hv⟩ := hs t (Ioc_subset_Icc_self ht) h
      rw [indicator_of_mem ht']
      exact hv
    _ ≤ ∫ t, (Icc L U).indicator (fun _ => H) t :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
    _ = (U - L) * H := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
        max_eq_left (sub_nonneg.mpr hLU), smul_eq_mul]

private theorem pair_in_strip {M i j : ℕ} {d e t : ℝ}
    (hp : 0 < tilePair M i j d e t) :
    0 < (4-d-e) * tilt t - ((i:ℝ)/M + (j:ℝ)/M) ∧
    (4-d-e) * tilt t - ((i:ℝ)/M + (j:ℝ)/M) < 2 * (1/(M:ℝ)) := by
  rw [tilePair_eq, lt_max_iff] at hp
  have h := sub_pos.mp (hp.resolve_right (lt_irrefl _))
  simp only [max_lt_iff, lt_min_iff, tileStart] at h
  constructor <;> linarith

private theorem shell_tilt {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Icc (1/2+a/2) (1/2+a)) : 0 ≤ tilt t ∧ tilt t ≤ a := by
  have hd : 0 < 1+t := by linarith [ht.1]
  unfold tilt
  exact ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_iff₀ hd).mpr
    (by nlinarith [ht.1, ht.2])⟩

private theorem slope_gap {s t : ℝ} (hs : s ∈ Icc (1/2) 1) (ht : t ∈ Icc (1/2) 1)
    (hst : s ≤ t) : t - s ≤ 4 * (tilt t - tilt s) := by
  have hd : 0 < 1+t := by linarith [ht.1]
  have hd' : 0 < 1+s := by linarith [hs.1]
  have heq : (tilt t - tilt s) * ((1+t)*(1+s)) = 3/2 * (t-s) := by
    unfold tilt
    field_simp
    ring
  have hnn : 0 ≤ tilt t - tilt s :=
    nonneg_of_mul_nonneg_left (by rw [heq]; exact mul_nonneg (by norm_num) (sub_nonneg.mpr hst))
      (mul_pos hd hd')
  have hle : (1+t)*(1+s) ≤ 4 := by
    nlinarith [hs.2, ht.2, mul_nonneg hd.le (sub_nonneg.mpr hs.2)]
  linarith only [mul_le_mul_of_nonneg_left hle hnn, heq, hst]

private theorem pair_distance {M i j : ℕ} {d e s t : ℝ}
    (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hs : s ∈ Icc (1/2) 1) (ht : t ∈ Icc (1/2) 1)
    (hps : 0 < tilePair M i j d e s) (hpt : 0 < tilePair M i j d e t) :
    t - s ≤ 8 * (1/(M:ℝ)) := by
  have hw : 0 ≤ 1/(M:ℝ) := by positivity
  rcases le_total t s with h | h
  · linarith
  have hdif := slope_gap hs ht h
  have hcoef : 2 ≤ 4-d-e := by linarith [(abs_le.mp hd).2, (abs_le.mp he).2]
  have hm := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ tilt t - tilt s by linarith only [hdif, h])
  linarith only [hw, hdif, hm, (pair_in_strip hps).1, (pair_in_strip hpt).2]

theorem integral_tilePair_eq_zero {M i j : ℕ} {d e a : ℝ} (hM : 0 < M)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (ha : 0 < a) (_ha' : a ≤ 1/2)
    (hfar : 6*a*(M:ℝ) < (i:ℝ) ∨ 6*a*(M:ℝ) < (j:ℝ)) :
    (∫ t in (1/2+a/2)..(1/2+a), tilePair M i j d e t) = 0 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hxy : 1/2+a/2 ≤ 1/2+a := by linarith
  calc
    _ = ∫ _t in (1/2+a/2)..(1/2+a), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hxy]
      intro t ht
      have hnn : 0 ≤ tilePair M i j d e t := by rw [tilePair_eq]; exact le_max_right _ _
      refine (eq_of_le_of_ge (le_of_not_gt ?_) hnn)
      intro hp
      obtain ⟨hlo,hhi⟩ := shell_tilt ha ht
      have hcoef : 4-d-e ≤ 6 := by linarith [(abs_le.mp hd).1, (abs_le.mp he).1]
      have hsum : (i:ℝ)/M + (j:ℝ)/M < 6*a := by
        linarith only [(pair_in_strip hp).1, mul_le_mul_of_nonneg_right hcoef hlo, hhi]
      have hi : (i:ℝ) / M < 6*a := by linarith [show 0 ≤ (j:ℝ)/M by positivity]
      have hj : (j:ℝ) / M < 6*a := by linarith [show 0 ≤ (i:ℝ)/M by positivity]
      rcases hfar with h | h
      · exact (not_lt.mpr ((div_lt_iff₀ hM').mp hi).le) h
      · exact (not_lt.mpr ((div_lt_iff₀ hM').mp hj).le) h
    _ = 0 := by simp


theorem integral_tilePair_le {M i j : ℕ} {d e a : ℝ} (hM : 0 < M)
    (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hi : ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → 0 ≤ tileStart M i d t)
    (hj : ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → 0 ≤ tileStart M j e t)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    (∫ t in (1/2+a/2)..(1/2+a), tilePair M i j d e t) ≤
      16 * (min a (1/(M:ℝ)))^2 := by
  have hw : 0 < 1/(M:ℝ) := by positivity
  have hxy : 1/2+a/2 ≤ 1/2+a := by linarith
  have hsub : Icc (1/2+a/2) (1/2+a) ⊆ Icc (1/2) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hn (t : ℝ) : 0 ≤ tilePair M i j d e t := by
    rw [tilePair_eq]
    exact le_max_right _ _
  rcases le_total a (1/(M:ℝ)) with h | h
  · rw [min_eq_left h]
    calc
      _ ≤ (1/2+a-(1/2+a/2)) * (4*a) := by
        refine integral_area_bound hxy hxy (by positivity) hn ?_
        intro t ht _
        refine ⟨ht, ?_⟩
        have ht' := hsub ht
        rw [tilePair_eq]
        refine max_le ?_ (by positivity)
        refine (sub_le_sub (min_le_right _ _) (le_max_left _ _)).trans ?_
        linarith only [hi t ht'.1 ht'.2, hj t ht'.1 ht'.2, (shell_tilt ha ht).2]
      _ ≤ 16 * a^2 := by nlinarith [sq_nonneg a]
  · rw [min_eq_right h]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ t ∈ Icc (1/2+a/2) (1/2+a),
        0 < tilePair M i j d e t → t ∈ Icc (s - 8 * (1/(M:ℝ))) (s + 8 * (1/(M:ℝ))) := by
      by_cases hex : ∃ s ∈ Icc (1/2+a/2) (1/2+a), 0 < tilePair M i j d e s
      · obtain ⟨s, hs, hps⟩ := hex
        refine ⟨s, fun t ht hpt => ?_⟩
        constructor
        · linarith only [pair_distance hd he (hsub ht) (hsub hs) hpt hps]
        · linarith only [pair_distance hd he (hsub hs) (hsub ht) hps hpt]
      · exact ⟨0, fun t ht hpt => (hex ⟨t, ht, hpt⟩).elim⟩
    calc
      _ ≤ (s + 8 * (1/(M:ℝ)) - (s - 8 * (1/(M:ℝ)))) * (1/(M:ℝ)) := by
        refine integral_area_bound hxy (by linarith) hw.le hn ?_
        intro t ht hp
        refine ⟨hs t ht hp, ?_⟩
        rw [tilePair_eq]
        refine max_le ?_ hw.le
        refine (sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans ?_
        exact le_of_eq (add_sub_cancel_left _ _)
      _ = 16 * (1/(M:ℝ))^2 := by ring

end Favard
