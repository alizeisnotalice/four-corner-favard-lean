import Favard.BalancedFlatCompactCDF

/-! Exact invariant density at the zero endpoint and cancellation of the
two symmetric perturbations on the first closed balanced cell. -/
namespace Favard.BalancedRows.FlatCompact

noncomputable section

def f (x : ℝ) : ℝ := (2/3)*V (2*(1-|x|))

theorem f_nonneg (x : ℝ) : 0 ≤ f x := by
  unfold f
  exact mul_nonneg (by norm_num) (V_cdf.bounds _).1

theorem f_le (x : ℝ) : f x ≤ 2/3 := by
  unfold f
  linarith only [(V_cdf.bounds (2*(1-|x|))).2]

theorem f_even (x : ℝ) : f (-x) = f x := by simp [f,abs_neg]

theorem f_positive_side {x : ℝ} (hx : 0≤x) : f x = (2/3)*V (2*(1-x)) := by
  rw [f,abs_of_nonneg hx]

theorem f_negative_side {x : ℝ} (hx : x≤0) : f x = (2/3)*V (2*(1+x)) := by
  rw [f,abs_of_nonpos hx]
  congr 2
  ring

theorem f_zero {x : ℝ} (hx : 1 ≤ |x|) : f x=0 := by
  rw [f,V_cdf.left _ (by linarith only [hx])]
  ring

theorem f_plateau {x : ℝ} (hx : |x|≤1/2) : f x=2/3 := by
  rw [f,V_cdf.right _ (by linarith only [hx]),mul_one]

theorem f_antitone {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : f y ≤ f x := by
  rw [f_positive_side hx,f_positive_side (hx.trans hxy)]
  exact mul_le_mul_of_nonneg_left (V_cdf.mono (by linarith only [hxy])) (by norm_num)

theorem f_ge_third {x : ℝ} (hx : |x|≤7/8) : 1/3 ≤ f x := by
  have hf : V (1/4)=1/2 := by
    rw [V_fixed (1/4)]
    unfold refine
    rw [V_cdf.right _ (by norm_num),V_cdf.left _ (by norm_num)]
    norm_num
  have h := V_cdf.mono (show (1/4:ℝ)≤2*(1-|x|) by linarith only [hx])
  rw [hf] at h
  unfold f
  linarith only [h]

theorem f_modulus (m : ℕ) {x y : ℝ} (h : |x-y| ≤ (1/4:ℝ)^m) :
    |f y-f x| ≤ (2/3:ℝ)*(1/2)^m := by
  have h' : |2*(1-|y|)-2*(1-|x|)| ≤ 2*(1/4:ℝ)^m := by
    rw [show 2*(1-|y|)-2*(1-|x|)=2*(|x|-|y|) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub x y).trans h) (by norm_num)
  rw [show f y-f x = (2/3)*(V (2*(1-|y|))-V (2*(1-|x|))) by unfold f; ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2/3)]
  exact mul_le_mul_of_nonneg_left (V_abs_increment m h') (by norm_num)

theorem f_complement {z : ℝ} (hl : -1/2≤z) (hu : z≤2) :
    f (z-3/2)+f z=2/3 := by
  by_cases hz : 0≤z
  · by_cases hs : z≤3/2
    · rw [f_negative_side (by linarith only [hs]), f_positive_side hz,
        show 2*(1+(z-3/2))=1-2*(1-z) by ring,
        V_symm (1-2*(1-z)),show 1-(1-2*(1-z))=2*(1-z) by ring]
      ring
    · rw [f_zero (show 1≤|z| from (by linarith only [lt_of_not_ge hs] : 1≤z).trans (le_abs_self _)),
        f_plateau (abs_le.mpr ⟨by linarith only [lt_of_not_ge hs],by linarith only [hu]⟩)]
      ring
  · rw [f_zero (show 1≤|z-3/2| from (by linarith only [lt_of_not_ge hz] :
        1 ≤ -(z-3/2)).trans (neg_le_abs _)),
      f_plateau (abs_le.mpr ⟨by linarith only [hl],by linarith only [lt_of_not_ge hz]⟩)]
    ring

def qp (g : ℝ → ℝ) (y s : ℝ) : ℝ := g (y-s)+g (y+s)

def Q (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  qp g (4*x) 3/2 + qp g (4*x) (3/2-δ)/2 + qp g (4*x) (3/2+δ)/2 +
    qp g (4*x) (2*δ)/5 + (3/5)*g (4*x)

theorem Q_mono (δ : ℝ) {g h : ℝ → ℝ} (hgh : g≤h) (x : ℝ) : Q δ g x ≤ Q δ h x := by
  unfold Q qp
  linarith only [hgh (4*x-3),hgh (4*x+3),hgh (4*x-(3/2-δ)),hgh (4*x+(3/2-δ)),
    hgh (4*x-(3/2+δ)),hgh (4*x+(3/2+δ)),hgh (4*x-2*δ),hgh (4*x+2*δ),hgh (4*x)]

theorem Q_shift_const (δ b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    Q δ (fun z => g z+b) x = Q δ g x + 4*b := by
  unfold Q qp
  ring

theorem Q_even (δ : ℝ) {g : ℝ → ℝ} (he : ∀ z, g (-z)=g z) (x : ℝ) :
    Q δ g (-x) = Q δ g x := by
  have h (y s : ℝ) : qp g (-y) s = qp g y s := by
    unfold qp
    rw [show -y-s= -(y+s) by ring,show -y+s= -(y-s) by ring,he,he,add_comm]
  unfold Q
  rw [show 4*(-x)= -(4*x) by ring]
  simp only [h,he]

theorem Q_pos (δ : ℝ) {g : ℝ → ℝ} (hg : ∀ z, 1 < |z| → g z=0) {x : ℝ}
    (hx : 0≤x) (h₀ : 0≤δ) (hδ : δ≤1/4) :
    Q δ g x = g (4*x-3)/2 + qp g (4*x-3/2) δ/2 +
      qp g (4*x) (2*δ)/5 + (3/5)*g (4*x) := by
  have hz (s : ℝ) (hs : 1<s) : g (4*x+s)=0 :=
    hg _ ((show 1<4*x+s by linarith only [hx,hs]).trans_le (le_abs_self _))
  unfold Q
  simp only [qp,hz 3 (by norm_num),hz (3/2-δ) (by linarith only [hδ]),
    hz (3/2+δ) (by linarith only [h₀]),add_zero]
  rw [show 4*x-(3/2-δ)=4*x-3/2+δ by ring,
    show 4*x-(3/2+δ)=4*x-3/2-δ by ring]
  ring

theorem Q_tail (δ : ℝ) {g : ℝ → ℝ} (hg : ∀ z, 1 < |z| → g z=0) {x : ℝ}
    (hx : 3/4≤x) (h₀ : 0≤δ) (hδ : δ≤1/4) :
    Q δ g x = g (4*x-3)/2 := by
  rw [Q_pos δ hg (by linarith only [hx]) h₀ hδ]
  have hz (z : ℝ) (h : 1<z) : g z=0 := hg z (h.trans_le (le_abs_self _))
  rw [qp,qp,hz (4*x-3/2-δ) (by linarith only [hx,hδ]),
    hz (4*x-3/2+δ) (by linarith only [hx,h₀]),
    hz (4*x-2*δ) (by linarith only [hx,hδ]),
    hz (4*x+2*δ) (by linarith only [hx,h₀]),hz (4*x) (by linarith only [hx])]
  ring

private theorem Q_zero_pos {x : ℝ} (hx : 0≤x) :
    Q 0 f x=f (4*x-3)/2+f (4*x-3/2)+f (4*x) := by
  rw [Q_pos 0 (fun _ h => f_zero h.le) hx (by norm_num) (by norm_num)]
  simp only [qp,mul_zero,sub_zero,add_zero]
  ring

theorem density_fixed (x : ℝ) : Q 0 f x=f x := by
  suffices h : ∀ y≥0, Q 0 f y=f y by
    rcases le_total 0 x with hx|hx
    · exact h x hx
    · simpa only [Q_even 0 f_even,f_even] using h (-x) (neg_nonneg.mpr hx)
  intro x hx
  rw [Q_zero_pos hx]
  by_cases h₁ : x≤3/8
  · rw [f_zero ((by linarith only [h₁] : 1 ≤ -(4*x-3)).trans (neg_le_abs _)),
      f_plateau (x:=x) (by rw [abs_of_nonneg hx]; linarith only [h₁])]
    have h := f_complement (z:=4*x) (by linarith only [hx]) (by linarith only [h₁])
    linarith only [h]
  have h₁' := lt_of_not_ge h₁
  by_cases h₂ : x≤1/2
  · rw [f_zero ((by linarith only [h₂] : 1 ≤ -(4*x-3)).trans (neg_le_abs _)),
      f_plateau (abs_le.mpr ⟨by linarith only [h₁'],by linarith only [h₂]⟩),
      f_zero ((by linarith only [h₁'] : 1≤4*x).trans (le_abs_self _)),
      f_plateau (x:=x) (by rwa [abs_of_nonneg hx])]
    ring
  have h₂' := lt_of_not_ge h₂
  rw [f_zero ((by linarith only [h₂'] : 1≤4*x).trans (le_abs_self _)),add_zero,
    f_positive_side hx,f_positive_side (show 0≤4*x-3/2 by linarith only [h₂'])]
  let t := 2*(1-x)
  have hf := V_fixed t
  rw [refine] at hf
  by_cases h₃ : x≤3/4
  · rw [f_negative_side (by linarith only [h₃]),
      show 2*(1+(4*x-3))=1-(4*t-3) by dsimp [t]; ring,
      show 2*(1-(4*x-3/2))=4*t-3 by dsimp [t]; ring]
    rw [V_cdf.right (4*t) (by dsimp [t]; linarith only [h₃])] at hf
    have hs := V_symm (4*t-3)
    change _ = (2/3)*V t
    linarith only [hf,hs]
  · have h₃' := lt_of_not_ge h₃
    rw [f_positive_side (by linarith only [h₃']),
      show 2*(1-(4*x-3))=4*t by dsimp [t]; ring,
      show 2*(1-(4*x-3/2))=4*t-3 by dsimp [t]; ring]
    rw [V_cdf.left (4*t-3) (by dsimp [t]; linarith only [h₃'])] at hf ⊢
    change _ = (2/3)*V t
    linarith only [hf]

def width : ℝ := (1/4)^12
def ripple : ℝ := (2/3)*(1/2)^12

/-- The two half-increments have opposite signs, so their difference is
bounded by one modulus rather than twice the modulus. -/
theorem pair_ripple {y a b : ℝ} (hy : 0≤y) (ha : 0≤a) (hab : a≤b)
    (hgap : b-a≤width) (hb : b≤2*width) :
    |qp f y b-qp f y a| ≤ ripple := by
  by_cases h : b≤y
  · have hl := f_antitone (show 0≤y-b by linarith) (show y-b≤y-a by linarith)
    have hr := f_antitone (show 0≤y+a by linarith) (show y+a≤y+b by linarith)
    have hm₀ := f_modulus 12 (x:=y-a) (y:=y-b) (by
      rw [show (y-a)-(y-b)=b-a by ring,abs_of_nonneg (by linarith only [hab])]
      exact hgap)
    have hm₁ := f_modulus 12 (x:=y+b) (y:=y+a) (by
      rw [show (y+b)-(y+a)=b-a by ring,abs_of_nonneg (by linarith only [hab])]
      exact hgap)
    have hl' := (le_abs_self (f (y-b)-f (y-a))).trans hm₀
    have hr' := (le_abs_self (f (y+a)-f (y+b))).trans hm₁
    unfold qp ripple
    exact abs_le.mpr ⟨by linarith only [hl,hr'],by linarith only [hr,hl']⟩
  · have hx : y≤b := le_of_not_ge h
    have hbig : 2*b ≤ 1/2 := by
      unfold width at hb
      norm_num at hb
      linarith only [hb]
    have hb₀ : 0≤b := ha.trans hab
    unfold qp
    rw [f_plateau (abs_le.mpr ⟨by linarith only [hy,hbig,hb₀],by linarith only [hx,hbig,hb₀]⟩ : |y-b|≤1/2),
      f_plateau (abs_le.mpr ⟨by linarith only [hy,hb₀],by linarith only [hx,hbig]⟩ : |y+b|≤1/2),
      f_plateau (abs_le.mpr ⟨by linarith only [hy,hbig,hb₀,hab],by linarith only [hx,hbig,hb₀,ha]⟩ : |y-a|≤1/2),
      f_plateau (abs_le.mpr ⟨by linarith only [hy,ha],by linarith only [hab,hx,hbig]⟩ : |y+a|≤1/2)]
    simp [ripple]

theorem perturbation {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤width) (x : ℝ) :
    |Q δ f x - f x| ≤ ripple/2 := by
  suffices h : ∀ y≥0, |Q δ f y-f y|≤ripple/2 by
    rcases le_total 0 x with hx|hx
    · exact h x hx
    · simpa only [Q_even δ f_even,f_even] using h (-x) (neg_nonneg.mpr hx)
  intro x hx
  have hd : δ≤1/4 := by
    unfold width at hδ
    norm_num at hδ
    linarith only [hδ]
  have hs : δ≤2*width := by unfold width at *; linarith only [hδ,h₀]
  have hw₀ : 0≤width := by unfold width; positivity
  have hzero := density_fixed x
  rw [← hzero]
  rw [Q_pos δ (fun _ h => f_zero h.le) hx h₀ hd,
    Q_pos 0 (fun _ h => f_zero h.le) hx (by norm_num) (by norm_num)]
  let y := 4*x
  change |(f (y-3)/2+qp f (y-3/2) δ/2+qp f y (2*δ)/5+(3/5)*f y) -
      (f (y-3)/2+qp f (y-3/2) 0/2+qp f y (2*0)/5+(3/5)*f y)|≤ripple/2
  have he : 2*δ ≤ 2*width := by linarith only [hδ]
  have hy : 0≤y := by dsimp [y]; linarith only [hx]
  by_cases hcenter : y≤3/2
  · have hc (s : ℝ) (h₀s : 0≤s) (hs' : s≤δ) :
        qp f (y-3/2) s+qp f y s = 4/3 := by
      unfold qp
      have hL := f_complement (z:=y-s) (by linarith only [hy,hs',hd])
        (by linarith only [hcenter,h₀s])
      have hR := f_complement (z:=y+s) (by linarith only [hy,h₀s])
        (by linarith only [hcenter,hs',hd])
      rw [show y-3/2-s=(y-s)-3/2 by ring,show y-3/2+s=(y+s)-3/2 by ring]
      linarith only [hL,hR]
    have hd₀ := abs_le.mp (pair_ripple hy (a:=0) (b:=δ) (by norm_num) h₀ (by simpa using hδ) hs)
    have hd₁ := abs_le.mp (pair_ripple hy (a:=δ) (b:=2*δ) h₀ (by linarith only [h₀])
      (by linarith only [hδ]) he)
    rw [show (2*0:ℝ)=0 by ring]
    refine abs_le.mpr ⟨?_,?_⟩ <;>
      linarith only [hc 0 (by norm_num) h₀,hc δ h₀ le_rfl,hd₀.1,hd₀.2,hd₁.1,hd₁.2]
  · have hy' : 3/2 < y := lt_of_not_ge hcenter
    have hc (s : ℝ) (hs₀ : 0≤s) (hs' : s≤2*δ) : qp f y s=0 := by
      unfold qp
      rw [f_zero ((show 1≤y-s by linarith only [hy',hs',hd]).trans (le_abs_self _)),
        f_zero ((show 1≤y+s by linarith only [hy',hs₀]).trans (le_abs_self _))]
      ring
    have hm := abs_le.mp (pair_ripple (y:=y-3/2) (a:=0) (b:=δ) (by linarith only [hy'])
      (by norm_num) h₀ (by simpa using hδ) hs)
    rw [hc (2*δ) (by linarith only [h₀]) le_rfl,hc (2*0) (by norm_num) (by linarith only [h₀])]
    exact abs_le.mpr ⟨by linarith only [hm.1],by linarith only [hm.2]⟩

end

end Favard.BalancedRows.FlatCompact
