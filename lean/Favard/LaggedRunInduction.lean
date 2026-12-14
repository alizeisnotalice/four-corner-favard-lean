import Favard.LaggedRunStage

/-! Induction from the exact stage margins and good-slope envelopes. -/
noncomputable section
open Set Favard.BalancedSchedule
namespace Favard

def laggedShortPrefix (last : ℕ) (P : List ℝ) : Prop :=
  ∃ j k i : ℕ, i ≤ last ∧ P = List.replicate j 192 ++ List.replicate k (i:ℝ)

def laggedOriginalPrefix (P : List ℝ) : Prop := ∃ j : ℕ, P = List.replicate j 192

theorem laggedOriginalPrefix_short (last : ℕ) {P : List ℝ} (hP : laggedOriginalPrefix P) :
    laggedShortPrefix last P := by
  obtain ⟨j,rfl⟩ := hP
  exact ⟨j,0,0,Nat.zero_le _,by simp⟩

structure LaggedLowerCosts where
  decay : ℕ → ℝ
  short : ℕ → ℝ
  long : ℕ → ℝ
  shortOpp : ℕ → ℝ
  longOpp : ℕ → ℝ
  shortAlpha : ℕ → ℝ
  longAlpha : ℕ → ℝ
  shortCap : ℕ → ℝ
  longCap : ℕ → ℝ

abbrev LaggedLowerCosts.eta (_ : LaggedLowerCosts) : ℝ := 91/10000

def LaggedLowerCosts.b (s : LaggedLowerCosts) (i : ℕ) : ℝ := (1/2+s.short i)/s.decay i

def LaggedLowerCosts.B (s : LaggedLowerCosts) (i : ℕ) : ℝ := max (s.b i) (2*s.b i-laggedHistoryBeta)

def laggedStageDiscrepancy (i : ℕ) (h : ℝ) (alpha : ℝ) : ℝ :=
  laggedPsi (i:ℝ)+alpha*laggedPsi h-(1+alpha)*laggedPsi ((i:ℝ)-1)

/-- Real arithmetic contracts for the checked stage recurrences. -/
structure LaggedLowerCosts.Valid (s : LaggedLowerCosts) (last : ℕ) : Prop where
  eta_nonneg : 0 ≤ s.eta
  decay_pos : ∀ i ≤ last, 0 < s.decay i
  short_nonneg : ∀ i ≤ last, 0 ≤ s.short i
  short_base : s.eta*s.b 0 < s.short 0
  long_base : s.eta*s.B 0 < s.long 0
  short_step : ∀ i ≤ last, 0 < i →
    0 < s.shortAlpha i ∧
    (i:ℝ)+s.shortAlpha i*s.shortOpp i = (1+s.shortAlpha i)*((i:ℝ)-1:ℝ) ∧
    0 ≤ laggedStageDiscrepancy i (s.shortOpp i) (s.shortAlpha i) ∧
    recurrenceCost (s.shortAlpha i) (s.short (i-1)) (s.shortCap i)
      (laggedStageDiscrepancy i (s.shortOpp i) (s.shortAlpha i)) (s.b i) < s.short i
  long_step : ∀ i ≤ last, 0 < i →
    0 < s.longAlpha i ∧
    (i:ℝ)+s.longAlpha i*s.longOpp i = (1+s.longAlpha i)*((i:ℝ)-1:ℝ) ∧
    0 ≤ laggedStageDiscrepancy i (s.longOpp i) (s.longAlpha i) ∧
    recurrenceCost (s.longAlpha i) (s.long (i-1)) (s.longCap i)
      (laggedStageDiscrepancy i (s.longOpp i) (s.longAlpha i)) (s.B i) < s.long i

/-- The angular inputs at one parameter outside the layer's exceptional set.
Only the original prefix and its once-reblocked versions occur in the lower
induction. Any upper-line reblocking is already in the opposing cap. -/
structure LaggedLowerPointwise (s : LaggedLowerCosts) (last n : ℕ) (w t A C : ℝ) : Prop where
  absolute_increment : ∀ i ≤ last, ∀ (P : List ℝ) (l : ℕ),
    laggedShortPrefix last P → (laggedHistoryBeta)*w ≤ P.length → P.length+l+1 ≤ n → l ≤ P.length →
    |laggedRunR P i (l+1) t-laggedRunR P i l t| ≤ C*Real.exp (w/2-s.decay i*l)
  short_opponent : ∀ i ≤ last, 0 < i → ∀ (P : List ℝ) (l : ℕ),
    laggedShortPrefix last P → (laggedHistoryBeta)*w ≤ P.length → P.length+l ≤ n → l ≤ P.length →
    laggedRunR P (s.shortOpp i) l t ≤ A*Real.exp (s.shortCap i*w)
  long_opponent : ∀ i ≤ last, 0 < i → ∀ (P : List ℝ) (l : ℕ),
    laggedOriginalPrefix P → (laggedHistoryBeta)*w ≤ P.length → P.length+l ≤ n →
    laggedRunR P (s.longOpp i) l t ≤ A*Real.exp (s.longCap i*w)

theorem laggedShortPrefix_positive {last : ℕ} (hlast : last ≤ 192) {P : List ℝ}
    (hP : laggedShortPrefix last P) : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192 := by
  obtain ⟨j,k,i,hi,rfl⟩ := hP
  intro h hh
  rcases List.mem_append.mp hh with hh | hh
  · rw [List.eq_of_mem_replicate hh]
    norm_num
  · rw [List.eq_of_mem_replicate hh]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hi.trans hlast)⟩

def laggedFlatRatioFactor : ℝ := (73*laggedLowerCap)⁻¹

theorem laggedFlatRatioFactor_pos : 0 < laggedFlatRatioFactor := by
  unfold laggedFlatRatioFactor
  positivity

/-- The archived flat test supplies the base lower line on the actual finite word. -/
theorem laggedRunR_flat_lower {last : ℕ} (hlast : last ≤ 192) {P : List ℝ}
    (hP : laggedShortPrefix last P) (b : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight) :
    laggedFlatRatioFactor*Real.exp (-(91/10000:ℝ)*b) ≤ laggedRunR P 0 b t := by
  let z := laggedU t/3
  have he : 3*z = laggedU t := by dsimp [z]; ring
  have hu : 3*z ∈ Set.Icc (13821/18432:ℝ) (13827/18432) := he.symm ▸ laggedU_mem_walls ht
  have h := laggedActive_flat_append_lower hu P (laggedShortPrefix_positive hlast hP) b
  rw [he] at h
  have hD := laggedRunD_pos P ht
  unfold laggedRunR laggedFlatRatioFactor
  apply (le_div_iff₀ hD).mpr
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity : 0 < 73*laggedLowerCap)]
  have hpow : Real.exp (-(91/10000:ℝ)*b) = laggedFlatDecay^b := by
    rw [mul_comm, Real.exp_nat_mul]
    rfl
  rw [hpow]
  exact h

theorem laggedAllShortStages {s : LaggedLowerCosts} {last : ℕ} (hs : s.Valid last) (hlast : last ≤ 192)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ last) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℝ} {b : ℕ},
      t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight → LaggedLowerPointwise s last n w t A C →
      laggedShortPrefix last P → (laggedHistoryBeta)*w ≤ P.length → P.length+b ≤ n → b ≤ P.length →
      Real.exp (-s.short i*w) ≤ laggedRunR P i b t := by
  induction i with
  | zero =>
    obtain ⟨W,hW,hstage⟩ := balancedBaseShort hs.eta_nonneg (hs.short_nonneg 0 hi)
      (hs.decay_pos 0 hi) laggedFlatRatioFactor_pos hC hs.short_base
    refine ⟨W,hW,?_⟩
    intro w hw n t P b ht hgood hP hm hn hb
    exact hstage w hw (fun l => laggedRunR P 0 l t) b
      (fun l _ => laggedRunR_flat_lower hlast hP l ht)
      (fun l hl => hgood.absolute_increment 0 hi P l hP hm (by omega) (by omega))
  | succ j ih =>
    obtain ⟨W,hW,hprev⟩ := ih (by omega)
    let i := j+1
    have hip : 0 < i := by dsimp [i]; omega
    obtain ⟨hα,hiLaw,hcost,hstrict⟩ := hs.short_step i hi hip
    obtain ⟨V,hV,hstage⟩ := laggedRunR_short_stage hα hiLaw (hs.decay_pos i hi) hC hA
      (hs.short_nonneg i hi) hcost hstrict
    refine ⟨max W V,hW.trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hgood hP hm hn hb
    apply hstage w ((le_max_right _ _).trans hw) ht
    · intro l hl
      have h := hprev w ((le_max_left _ _).trans hw) (P:=P) (b:=l) ht hgood
        hP hm (by omega) (hl.trans hb)
      simpa [i] using h
    · intro l hl
      exact hgood.short_opponent i hi hip P l hP hm (by omega) (hl.trans hb)
    · intro l hl
      exact hgood.absolute_increment i hi P l hP hm (by omega) (by omega)

theorem laggedAllLongStages {s : LaggedLowerCosts} {last : ℕ} (hs : s.Valid last) (hlast : last ≤ 192)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ last) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℝ} {b : ℕ},
      t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight → LaggedLowerPointwise s last n w t A C →
      laggedOriginalPrefix P → (laggedHistoryBeta)*w ≤ P.length → P.length+b ≤ n →
      Real.exp (-s.long i*w) ≤ laggedRunR P i b t := by
  have hReblock (i : ℕ) (hi : i ≤ last) :
      ∃ W ≥ (1:ℝ), ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℝ} {b : ℕ},
        t ∈ Set.Icc laggedFirstGapLeft laggedFirstGapRight → LaggedLowerPointwise s last n w t A C →
        laggedOriginalPrefix P → (laggedHistoryBeta)*w ≤ P.length → P.length+b ≤ n →
        ∀ l < b,
          let q := min l ((P.length+l)/2)
          let Q := P++List.replicate (l-q) (i:ℝ)
          Real.exp (-s.short i*w) ≤ laggedRunR Q i q t ∧
          |laggedRunR Q i (q+1) t-laggedRunR Q i q t| ≤ C*Real.exp (w/2-s.decay i*q) := by
    obtain ⟨W,hW,hshort⟩ := laggedAllShortStages hs hlast hA hC hi
    refine ⟨W,hW,?_⟩
    intro w hw n t P b ht hgood hP hm hn l hl
    let q := min l ((P.length+l)/2)
    let Q := P++List.replicate (l-q) (i:ℝ)
    have hq : q ≤ l := min_le_left _ _
    have he : Q.length = P.length+(l-q) := by simp [Q]
    have hQ : laggedShortPrefix last Q := by
      obtain ⟨j,hj⟩ := hP
      exact ⟨j,l-q,i,hi,by simp [Q,hj]⟩
    have hlen : q ≤ Q.length := by rw [he]; exact (balancedHistory_halftime (m:=P.length) (k:=l)).1
    have hm' : (laggedHistoryBeta)*w ≤ Q.length :=
      hm.trans (by exact_mod_cast (show P.length ≤ Q.length by omega))
    have htot : Q.length+q ≤ n := by rw [he]; omega
    have htot' : Q.length+q+1 ≤ n := by rw [he]; omega
    exact ⟨hshort w hw (P:=Q) (b:=q) ht hgood hQ hm' htot hlen,
      hgood.absolute_increment i hi Q q hQ hm' htot' hlen⟩
  induction i with
  | zero =>
    obtain ⟨W,hW,hreblock⟩ := hReblock 0 hi
    have hb₀ : 0 ≤ s.b 0 := div_nonneg (by linarith [hs.short_nonneg 0 hi]) (hs.decay_pos 0 hi).le
    obtain ⟨V,hV,hstage⟩ := balancedBaseLong hs.eta_nonneg hb₀ (hs.decay_pos 0 hi) laggedFlatRatioFactor_pos hC
      (le_max_left _ _) (le_max_right _ _) hs.long_base
    refine ⟨max W V,hW.trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hgood hP hm hn
    apply hstage w ((le_max_right _ _).trans hw) (fun l => laggedRunR P 0 l t) P.length b hm
      (fun l => laggedRunR_pos P 0 l ht)
      (fun l _ => laggedRunR_flat_lower hlast (laggedOriginalPrefix_short _ hP) l ht)
    intro l hl
    obtain ⟨hlo,hinc⟩ := hreblock w ((le_max_left _ _).trans hw) ht hgood hP hm hn l hl
    let q := min l ((P.length+l)/2)
    have hq : q ≤ l := min_le_left _ _
    have hr := laggedRunR_reblocked_increment P 0 (l-q) q ht hC hlo hinc
    rw [Nat.sub_add_cancel hq] at hr
    have he : s.decay 0*s.b 0 = 1/2+s.short 0 := by
      unfold LaggedLowerCosts.b
      field_simp [(hs.decay_pos 0 hi).ne']
    simpa only [q,he] using hr
  | succ j ih =>
    obtain ⟨W,hW,hprev⟩ := ih (by omega)
    let i := j+1
    have hip : 0 < i := by dsimp [i]; omega
    obtain ⟨U,hU,hreblock⟩ := hReblock i hi
    obtain ⟨hα,hiLaw,hcost,hstrict⟩ := hs.long_step i hi hip
    obtain ⟨V,hV,hstage⟩ := laggedRunR_long_stage hα hiLaw (hs.decay_pos i hi) hC hA
      (hs.short_nonneg i hi) (le_max_left _ _) (le_max_right _ _) hcost hstrict
    refine ⟨max (max W U) V,(hW.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hgood hP hm hn
    have hWU := (le_max_left (max W U) V).trans hw
    apply hstage w ((le_max_right _ _).trans hw) ht hm
    · intro l hl
      have h := hprev w ((le_max_left _ _).trans hWU) (P:=P) (b:=l) ht hgood
        hP hm (by omega)
      simpa [i] using h
    · intro l hl
      exact hgood.long_opponent i hi hip P l hP hm (by omega)
    · exact hreblock w ((le_max_right _ _).trans hWU) ht hgood hP hm hn

end Favard
