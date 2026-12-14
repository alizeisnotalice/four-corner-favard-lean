import Favard.BalancedHistoryBaseStage
import Favard.BalancedHistoryShortStage
import Favard.BalancedHistoryLongStage

/-! The lower induction after each integer row has been interpreted in real arithmetic. -/
noncomputable section
namespace Favard.BalancedSchedule

def shortPrefix (last : ℕ) (P : List ℤ) : Prop :=
  ∃ j k i : ℕ, i ≤ last ∧ P = List.replicate j 192 ++ List.replicate k (i:ℤ)

def originalPrefix (P : List ℤ) : Prop := ∃ j : ℕ, P = List.replicate j 192

theorem originalPrefix_short (last : ℕ) {P : List ℤ} (hP : originalPrefix P) :
    shortPrefix last P := by
  obtain ⟨j,rfl⟩ := hP
  exact ⟨j,0,0,Nat.zero_le _,by simp⟩

structure LowerCosts where
  eta : ℝ
  decay : ℕ → ℝ
  short : ℕ → ℝ
  long : ℕ → ℝ
  shortOpp : ℕ → ℤ
  longOpp : ℕ → ℤ
  shortAlpha : ℕ → ℝ
  longAlpha : ℕ → ℝ
  shortCap : ℕ → ℝ
  longCap : ℕ → ℝ

def LowerCosts.b (s : LowerCosts) (i : ℕ) : ℝ := (1/2+s.short i)/s.decay i

def LowerCosts.B (s : LowerCosts) (i : ℕ) : ℝ := max (s.b i) (2*s.b i-1033/1000)

def stageDiscrepancy (i : ℕ) (h : ℤ) (alpha : ℝ) : ℝ :=
  tiltPsi (i:ℤ)+alpha*tiltPsi h-(1+alpha)*tiltPsi ((i:ℤ)-1)

/-- Real arithmetic contracts for the checked stage recurrences. -/
structure LowerCosts.Valid (s : LowerCosts) (last : ℕ) : Prop where
  eta_nonneg : 0 ≤ s.eta
  decay_pos : ∀ i ≤ last, 0 < s.decay i
  short_nonneg : ∀ i ≤ last, 0 ≤ s.short i
  short_base : s.eta*s.b 0 < s.short 0
  long_base : s.eta*s.B 0 < s.long 0
  short_step : ∀ i ≤ last, 0 < i →
    0 < s.shortAlpha i ∧
    (i:ℝ)+s.shortAlpha i*s.shortOpp i = (1+s.shortAlpha i)*((i:ℤ)-1:ℤ) ∧
    0 ≤ stageDiscrepancy i (s.shortOpp i) (s.shortAlpha i) ∧
    recurrenceCost (s.shortAlpha i) (s.short (i-1)) (s.shortCap i)
      (stageDiscrepancy i (s.shortOpp i) (s.shortAlpha i)) (s.b i) < s.short i
  long_step : ∀ i ≤ last, 0 < i →
    0 < s.longAlpha i ∧
    (i:ℝ)+s.longAlpha i*s.longOpp i = (1+s.longAlpha i)*((i:ℤ)-1:ℤ) ∧
    0 ≤ stageDiscrepancy i (s.longOpp i) (s.longAlpha i) ∧
    recurrenceCost (s.longAlpha i) (s.long (i-1)) (s.longCap i)
      (stageDiscrepancy i (s.longOpp i) (s.longAlpha i)) (s.B i) < s.long i

/-- The angular inputs at one parameter outside the layer's exceptional set.
Only the original prefix and its once-reblocked versions occur in the lower
induction. Any upper-line reblocking is already in the opposing cap. -/
structure LowerPointwise (s : LowerCosts) (last n : ℕ) (w t A C : ℝ) : Prop where
  flat_lower : ∀ (P : List ℤ) (l : ℕ),
    shortPrefix last P → (1033/1000:ℝ)*w ≤ P.length → P.length+l ≤ n →
    A*Real.exp (-s.eta*l) ≤ historyR P 0 l t
  absolute_increment : ∀ i ≤ last, ∀ (P : List ℤ) (l : ℕ),
    shortPrefix last P → (1033/1000:ℝ)*w ≤ P.length → P.length+l+1 ≤ n → l ≤ P.length →
    |historyR P i (l+1) t-historyR P i l t| ≤ C*Real.exp (w/2-s.decay i*l)
  short_opponent : ∀ i ≤ last, 0 < i → ∀ (P : List ℤ) (l : ℕ),
    shortPrefix last P → (1033/1000:ℝ)*w ≤ P.length → P.length+l ≤ n → l ≤ P.length →
    historyR P (s.shortOpp i) l t ≤ A*Real.exp (s.shortCap i*w)
  long_opponent : ∀ i ≤ last, 0 < i → ∀ (P : List ℤ) (l : ℕ),
    originalPrefix P → (1033/1000:ℝ)*w ≤ P.length → P.length+l ≤ n →
    historyR P (s.longOpp i) l t ≤ A*Real.exp (s.longCap i*w)

theorem allShortStages {s : LowerCosts} {last : ℕ} (hs : s.Valid last)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ last) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℤ} {b : ℕ},
      1/2 < t → t ≤ 1 → LowerPointwise s last n w t A C →
      shortPrefix last P → (1033/1000:ℝ)*w ≤ P.length → P.length+b ≤ n → b ≤ P.length →
      Real.exp (-s.short i*w) ≤ historyR P i b t := by
  induction i with
  | zero =>
    obtain ⟨W,hW,hstage⟩ := balancedBaseShort hs.eta_nonneg (hs.short_nonneg 0 hi)
      (hs.decay_pos 0 hi) hA hC hs.short_base
    refine ⟨W,hW,?_⟩
    intro w hw n t P b ht hu hgood hP hm hn hb
    exact hstage w hw (fun l => historyR P 0 l t) b
      (fun l hl => hgood.flat_lower P l hP hm (by omega))
      (fun l hl => hgood.absolute_increment 0 hi P l hP hm (by omega) (by omega))
  | succ j ih =>
    obtain ⟨W,hW,hprev⟩ := ih (by omega)
    let i := j+1
    have hip : 0 < i := by dsimp [i]; omega
    obtain ⟨hα,hiLaw,hcost,hstrict⟩ := hs.short_step i hi hip
    obtain ⟨V,hV,hstage⟩ := historyR_short_stage hα hiLaw (hs.decay_pos i hi) hC hA
      (hs.short_nonneg i hi) hcost hstrict
    refine ⟨max W V,hW.trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hu hgood hP hm hn hb
    apply hstage w ((le_max_right _ _).trans hw) ht hu
    · intro l hl
      have h := hprev w ((le_max_left _ _).trans hw) (P:=P) (b:=l) ht hu hgood
        hP hm (by omega) (hl.trans hb)
      simpa [i] using h
    · intro l hl
      exact hgood.short_opponent i hi hip P l hP hm (by omega) (hl.trans hb)
    · intro l hl
      exact hgood.absolute_increment i hi P l hP hm (by omega) (by omega)

theorem allLongStages {s : LowerCosts} {last : ℕ} (hs : s.Valid last)
    {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ last) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℤ} {b : ℕ},
      1/2 < t → t ≤ 1 → LowerPointwise s last n w t A C →
      originalPrefix P → (1033/1000:ℝ)*w ≤ P.length → P.length+b ≤ n →
      Real.exp (-s.long i*w) ≤ historyR P i b t := by
  have hReblock (i : ℕ) (hi : i ≤ last) :
      ∃ W ≥ (1:ℝ), ∀ w ≥ W, ∀ {n : ℕ} {t : ℝ} {P : List ℤ} {b : ℕ},
        1/2 < t → t ≤ 1 → LowerPointwise s last n w t A C →
        originalPrefix P → (1033/1000:ℝ)*w ≤ P.length → P.length+b ≤ n →
        ∀ l < b,
          let q := min l ((P.length+l)/2)
          let Q := P++List.replicate (l-q) (i:ℤ)
          Real.exp (-s.short i*w) ≤ historyR Q i q t ∧
          |historyR Q i (q+1) t-historyR Q i q t| ≤ C*Real.exp (w/2-s.decay i*q) := by
    obtain ⟨W,hW,hshort⟩ := allShortStages hs hA hC hi
    refine ⟨W,hW,?_⟩
    intro w hw n t P b ht hu hgood hP hm hn l hl
    let q := min l ((P.length+l)/2)
    let Q := P++List.replicate (l-q) (i:ℤ)
    have hq : q ≤ l := min_le_left _ _
    have he : Q.length = P.length+(l-q) := by simp [Q]
    have hQ : shortPrefix last Q := by
      obtain ⟨j,hj⟩ := hP
      exact ⟨j,l-q,i,hi,by simp [Q,hj]⟩
    have hlen : q ≤ Q.length := by rw [he]; exact (balancedHistory_halftime (m:=P.length) (k:=l)).1
    have hm' : (1033/1000:ℝ)*w ≤ Q.length :=
      hm.trans (by exact_mod_cast (show P.length ≤ Q.length by omega))
    have htot : Q.length+q ≤ n := by rw [he]; omega
    have htot' : Q.length+q+1 ≤ n := by rw [he]; omega
    exact ⟨hshort w hw (P:=Q) (b:=q) ht hu hgood hQ hm' htot hlen,
      hgood.absolute_increment i hi Q q hQ hm' htot' hlen⟩
  induction i with
  | zero =>
    obtain ⟨W,hW,hreblock⟩ := hReblock 0 hi
    have hb₀ : 0 ≤ s.b 0 := div_nonneg (by linarith [hs.short_nonneg 0 hi]) (hs.decay_pos 0 hi).le
    obtain ⟨V,hV,hstage⟩ := balancedBaseLong hs.eta_nonneg hb₀ (hs.decay_pos 0 hi) hA hC
      (le_max_left _ _) (le_max_right _ _) hs.long_base
    refine ⟨max W V,hW.trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hu hgood hP hm hn
    apply hstage w ((le_max_right _ _).trans hw) (fun l => historyR P 0 l t) P.length b hm
      (fun l => historyR_pos P 0 l ht hu)
      (fun l hl => hgood.flat_lower P l (originalPrefix_short _ hP) hm (by omega))
    intro l hl
    obtain ⟨hlo,hinc⟩ := hreblock w ((le_max_left _ _).trans hw) ht hu hgood hP hm hn l hl
    let q := min l ((P.length+l)/2)
    have hq : q ≤ l := min_le_left _ _
    have hr := historyR_reblocked_increment P 0 (l-q) q ht hu hC hlo hinc
    rw [Nat.sub_add_cancel hq] at hr
    have he : s.decay 0*s.b 0 = 1/2+s.short 0 := by
      unfold LowerCosts.b
      field_simp [(hs.decay_pos 0 hi).ne']
    simpa only [q,he] using hr
  | succ j ih =>
    obtain ⟨W,hW,hprev⟩ := ih (by omega)
    let i := j+1
    have hip : 0 < i := by dsimp [i]; omega
    obtain ⟨U,hU,hreblock⟩ := hReblock i hi
    obtain ⟨hα,hiLaw,hcost,hstrict⟩ := hs.long_step i hi hip
    obtain ⟨V,hV,hstage⟩ := historyR_long_stage hα hiLaw (hs.decay_pos i hi) hC hA
      (hs.short_nonneg i hi) (le_max_left _ _) (le_max_right _ _) hcost hstrict
    refine ⟨max (max W U) V,(hW.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
    intro w hw n t P b ht hu hgood hP hm hn
    have hWU := (le_max_left (max W U) V).trans hw
    apply hstage w ((le_max_right _ _).trans hw) ht hu hm
    · intro l hl
      have h := hprev w ((le_max_left _ _).trans hWU) (P:=P) (b:=l) ht hu hgood
        hP hm (by omega)
      simpa [i] using h
    · intro l hl
      exact hgood.long_opponent i hi hip P l hP hm (by omega)
    · exact hreblock w ((le_max_right _ _).trans hWU) ht hu hgood hP hm hn

end Favard.BalancedSchedule
