import Favard.BalancedRows

/-! The rational chain of the inner and outer flat-law parameter cells. -/

namespace Favard.BalancedRows

def Row.left (r : Row) : ℚ := (r.a : ℚ)/r.R
def Row.right (r : Row) : ℚ := (r.b : ℚ)/r.R

def chain (ppm : ℕ) (l u : ℚ) : List Row → Prop
  | [] => l = u
  | r :: rows => 0 < r.R ∧ r.R % 2 = 0 ∧ r.ppm = ppm ∧ l = r.left ∧ r.left ≤ r.right ∧
    chain ppm r.right u rows

def chainDecidable (ppm : ℕ) (l u : ℚ) (rows : List Row) : Decidable (chain ppm l u rows) :=
  match rows with
  | [] => inferInstanceAs (Decidable (l = u))
  | r :: rows =>
    letI := chainDecidable ppm r.right u rows
    inferInstanceAs (Decidable (0 < r.R ∧ r.R % 2 = 0 ∧ r.ppm = ppm ∧ l = r.left ∧ r.left ≤ r.right ∧
      chain ppm r.right u rows))

instance (ppm : ℕ) (l u : ℚ) (rows : List Row) : Decidable (chain ppm l u rows) :=
  chainDecidable ppm l u rows

theorem chain_covers {l u : ℚ} {ppm : ℕ} {rows : List Row} (hn : rows ≠ [])
    (hc : chain ppm l u rows) {δ : ℝ} (hl : (l:ℝ) ≤ δ) (hu : δ ≤ (u:ℝ)) :
    ∃ r ∈ rows, 0 < r.R ∧ r.R % 2 = 0 ∧ r.ppm = ppm ∧
      (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b := by
  induction rows generalizing l with
  | nil => contradiction
  | cons r rows ih =>
    obtain ⟨hR,hEven,hppm,hr,_,hc'⟩ := hc
    have hR' : 0 < (r.R:ℝ) := by exact_mod_cast hR
    rw [hr] at hl
    by_cases h : δ ≤ (r.right:ℝ)
    · refine ⟨r, List.mem_cons_self, hR, hEven, hppm, ?_, ?_⟩
      · have h' : (r.a:ℝ)/r.R ≤ δ := by simpa [Row.left] using hl
        simpa [mul_comm] using (div_le_iff₀ hR').mp h'
      · have h' : δ ≤ (r.b:ℝ)/r.R := by simpa [Row.right] using h
        simpa [mul_comm] using (le_div_iff₀ hR').mp h'
    · have hn' : rows ≠ [] := by
        rintro rfl
        have he : r.right = u := hc'
        rw [he] at h
        exact h hu
      obtain ⟨s, hs, hs'⟩ := ih hn' hc' (le_of_not_ge h)
      exact ⟨s, List.mem_cons_of_mem _ hs, hs'⟩
theorem chain_of_metadata (ppm : Nat) (leftNum : Int) (leftDen : Nat)
    (rightNum : Int) (rightDen : Nat) (rows : List Row)
    (hl : 0 < leftDen) (hu : 0 < rightDen)
    (hc : chainMetadata ppm leftNum leftDen rightNum rightDen rows = true) :
    chain ppm ((leftNum : ℚ)/leftDen) ((rightNum : ℚ)/rightDen) rows := by
  have hl' : (leftDen:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hl)
  have hu' : (rightDen:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu)
  induction rows generalizing leftNum leftDen with
  | nil =>
    have hc' : leftNum * (rightDen:Int) = rightNum * (leftDen:Int) := by
      simpa only [chainMetadata, beq_iff_eq] using hc
    exact (div_eq_div_iff hl' hu').mpr (by exact_mod_cast hc')
  | cons r rows ih =>
    simp only [chainMetadata, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hR,hE⟩,hp⟩,hh⟩,hab⟩,hnext⟩ := hc
    have hR' : (0:ℚ) < r.R := by exact_mod_cast hR
    refine ⟨hR,hE,hp,?_,?_,ih r.b r.R hR hnext (ne_of_gt hR')⟩
    · exact (div_eq_div_iff hl' (ne_of_gt hR')).mpr (by exact_mod_cast hh)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hR'.le

theorem innerChain : chain 330 0 (1/8192) innerRows := by
  simpa using chain_of_metadata 330 0 1 1 8192 innerRows (by decide) (by decide) innerMetadata

theorem outerChain : chain 1800 (1/8192) (55/262144) outerRows := by
  exact chain_of_metadata 1800 1 8192 55 262144 outerRows (by decide) (by decide) outerMetadata

theorem innerCover {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/8192) :
    ∃ r ∈ innerRows, 0 < r.R ∧ r.R % 2 = 0 ∧ r.ppm = 330 ∧
      (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b :=
  chain_covers (by decide) innerChain (by simpa using h₀) (by simpa using h₁)

theorem outerCover {δ : ℝ} (h₀ : 1/8192 ≤ δ) (h₁ : δ ≤ 19/92160) :
    ∃ r ∈ outerRows, 0 < r.R ∧ r.R % 2 = 0 ∧ r.ppm = 1800 ∧
      (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b :=
  chain_covers (by decide) outerChain (by simpa using h₀)
    (by push_cast; linarith only [h₁])

end Favard.BalancedRows
