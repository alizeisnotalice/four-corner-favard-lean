import Favard.BalancedHistoryMargin

/-! Both base stages, using only the flat lower envelope. -/
noncomputable section
namespace Favard

private theorem flat_before_cut {F : ℕ → ℝ} {A eta cut w : ℝ} {l : ℕ}
    (hA : 0 ≤ A) (heta : 0 ≤ eta) (hcut : (l:ℝ) ≤ cut*w+1)
    (hF : A*Real.exp (-eta*l) ≤ F l) :
    (A*Real.exp (-eta))*Real.exp (-(eta*cut)*w) ≤ F l := by
  apply le_trans _ hF
  rw [mul_assoc A,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  have h := mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr heta)
  linarith only [h]

theorem balancedBaseShort {eta S d A C : ℝ} (heta : 0 ≤ eta) (hS : 0 ≤ S)
    (hd : 0 < d) (hA : 0 < A) (hC : 0 ≤ C) (hstrict : eta*((1/2+S)/d) < S) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ (F : ℕ → ℝ) (b : ℕ),
      (∀ l ≤ b, A*Real.exp (-eta*l) ≤ F l) →
      (∀ l < b, |F (l+1)-F l| ≤ C*Real.exp (w/2-d*l)) →
      Real.exp (-S*w) ≤ F b := by
  let cut := (1/2+S)/d
  have hcut : 0 ≤ cut := div_nonneg (by linarith) hd.le
  obtain ⟨W,hW,hstage⟩ := balancedShortCut_uniform hd hC
    (mul_pos hA (Real.exp_pos (-eta))) hstrict
  refine ⟨W,hW,?_⟩
  intro w hw F b hF hinc
  let K := ⌈cut*w⌉₊
  have hw₀ : 0 ≤ w := by linarith
  have hK : (1/2+S)*w ≤ d*(K:ℝ) := by
    calc
      _ = cut*w*d := by dsimp [cut]; field_simp
      _ ≤ (K:ℝ)*d := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd.le
      _ = _ := by ring
  have hK' : (K:ℝ) ≤ cut*w+1 := (Nat.ceil_lt_add_one (mul_nonneg hcut hw₀)).le
  exact hstage w hw F K b hK
    (fun l hl =>
      let ⟨hlK,hlb⟩ := le_min_iff.mp hl
      flat_before_cut hA.le heta ((Nat.cast_le.mpr hlK).trans hK') (hF l hlb))
    (fun l _ hl => hinc l hl)

theorem balancedBaseLong {eta Y d btime beta B A C : ℝ} (heta : 0 ≤ eta)
    (hbtime : 0 ≤ btime) (hd : 0 < d) (hA : 0 < A) (hC : 0 ≤ C)
    (hB : btime ≤ B) (hB' : 2*btime-beta ≤ B) (hstrict : eta*B < Y) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ (F : ℕ → ℝ) (m b : ℕ),
      beta*w ≤ m → (∀ l, 0 < F l) →
      (∀ l ≤ b, A*Real.exp (-eta*l) ≤ F l) →
      (∀ l < b, |F (l+1)/F l-1| ≤ C*Real.exp (d*btime*w-d*(min l ((m+l)/2):ℕ))) →
      Real.exp (-Y*w) ≤ F b := by
  let eps := (Y-eta*B)/(2*(eta+1))
  let s := eta*(B+eps)
  let factor := A*Real.exp (-eta)
  have hη : 0 < eta+1 := by linarith
  have heps : 0 < eps := div_pos (sub_pos.mpr hstrict) (by positivity)
  have hprod : eta*eps ≤ (Y-eta*B)/2 := by
    calc
      _ ≤ (eta+1)*eps := by gcongr; linarith
      _ = _ := by dsimp [eps]; field_simp [hη.ne']
  have hs : s < Y := by dsimp [s]; nlinarith only [hprod,hstrict]
  have hfactor : 0 < factor := mul_pos hA (Real.exp_pos _)
  obtain ⟨U,hU,hGeom⟩ := balancedLongCut_uniform hd heps hC
  obtain ⟨V,_,hMargin⟩ :=
    balanced_exponent_margin_eventual (A:=3/4*factor) (B:=1) (by positivity) (sub_pos.mpr hs)
  refine ⟨max U V,hU.trans (le_max_left _ _),?_⟩
  intro w hw F m b hm hF hflat hinc
  have hUw := (le_max_left U V).trans hw
  have hw₀ : 0 ≤ w := by linarith
  let K := ⌈(B+eps)*w⌉₊
  have hK : (B+eps)*w ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ (B+eps)*w+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (add_nonneg (hbtime.trans hB) heps.le) hw₀)).le
  have hpre (l : ℕ) (hl : l ≤ min K b) : factor*Real.exp (-s*w) ≤ F l :=
    let ⟨hlK,hlb⟩ := le_min_iff.mp hl
    flat_before_cut hA.le heta ((Nat.cast_le.mpr hlK).trans hK') (hflat l hlb)
  have hGain : Real.exp (-Y*w) ≤ (3/4)*factor*Real.exp (-s*w) := by
    have h := mul_le_mul_of_nonneg_right (hMargin w ((le_max_right U V).trans hw))
      (Real.exp_pos (-Y*w)).le
    rw [one_mul,mul_assoc,← Real.exp_add,show (Y-s)*w+-Y*w=-s*w by ring] at h
    exact h
  apply hGain.trans
  rw [mul_assoc]
  by_cases hKb : K ≤ b
  · exact (mul_le_mul_of_nonneg_left (hpre K (le_min le_rfl hKb)) (by norm_num)).trans
      (balancedLongCut_exp hw₀ heps.le hd hC hF hKb hK hm hB hB' (hGeom _ hUw)
        (fun l _ hl => hinc l hl))
  · exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (hpre b (le_min (le_of_not_ge hKb) le_rfl))

end Favard
