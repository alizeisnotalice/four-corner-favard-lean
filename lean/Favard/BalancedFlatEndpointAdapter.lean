import Favard.BalancedEndpointFlat
import Favard.BalancedFlatArchivedCells
import Favard.FlatInner31LowerComplete
import Favard.FlatInner31UpperComplete
import Favard.FlatOuter32LowerComplete
import Favard.FlatOuter32UpperComplete
import Favard.FlatOuter54LowerComplete
import Favard.FlatOuter54UpperComplete

/-! The analytic adapter from the exact archived scalar checks to the
flat input for both balanced endpoint zones. -/
namespace Favard.BalancedRows

open Set MeasureTheory Filter
open Favard.BalancedSchedule Favard.TiltedPositiveAngular

noncomputable section

def rawFlatRow (r : Row) : Prop :=
  ∃ lo hi : ℕ → ℕ, LowerChecked r lo ∧ UpperChecked r hi

def firstFlatRow : Row := ⟨16777216, 0, 1, 330, 23, 25⟩
def flatRow31 : Row := ⟨262144, 31, 32, 330, 42, 39⟩
def flatRow32 : Row := ⟨262144, 32, 33, 1800, 26, 26⟩
def flatRow54 : Row := ⟨262144, 54, 55, 1800, 31, 32⟩

/-- The exact arithmetic still needed for the inner endpoint zone. -/
def InnerFlatRemaining : Prop :=
  ∀ r ∈ innerRows, r ≠ firstFlatRow → r ≠ flatRow31 → rawFlatRow r

/-- The exact arithmetic still needed for the outer endpoint zone. -/
def OuterFlatRemaining : Prop :=
  ∀ r ∈ outerRows, r ≠ flatRow32 → r ≠ flatRow54 → rawFlatRow r

theorem flatRow31_checked : rawFlatRow flatRow31 :=
  ⟨FlatInner31Lower.v, FlatInner31Upper.v,
    FlatInner31Lower.grid_checked, FlatInner31Upper.grid_checked⟩

theorem flatRow32_checked : rawFlatRow flatRow32 :=
  ⟨FlatOuter32Lower.v, FlatOuter32Upper.v,
    FlatOuter32Lower.grid_checked, FlatOuter32Upper.grid_checked⟩

theorem flatRow54_checked : rawFlatRow flatRow54 :=
  ⟨FlatOuter54Lower.v, FlatOuter54Upper.v,
    FlatOuter54Lower.grid_checked, FlatOuter54Upper.grid_checked⟩

/-- A finite collection of exact witnesses has a common integer bound on
its grid sizes and active ordinates. No bound on the supplied values is
needed as an additional arithmetic hypothesis. -/
private theorem rawRows_bounded (rows : List Row) (h : ∀ r ∈ rows, rawFlatRow r) :
    ∃ M : ℕ, ∀ r ∈ rows, ∃ lo hi : ℕ → ℕ, LowerChecked r lo ∧ UpperChecked r hi ∧
      r.R ≤ M ∧ ∀ j < r.R, lo j ≤ M ∧ hi j ≤ M := by
  induction rows with
  | nil => exact ⟨0, by simp⟩
  | cons head tail ih =>
    obtain ⟨M, hM⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    obtain ⟨lo,hi,hlo,hhi⟩ := h head List.mem_cons_self
    let N := (Finset.range head.R).sum (fun j => lo j+hi j)
    refine ⟨M+head.R+N, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl|htail
    · refine ⟨lo,hi,hlo,hhi,by omega, ?_⟩
      intro j hj
      have hj' : lo j+hi j ≤ N :=
        Finset.single_le_sum (f := fun j => lo j+hi j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hj)
      exact ⟨by omega, by omega⟩
    · obtain ⟨l,u,hl,hu,hr,hvals⟩ := hM r htail
      exact ⟨l,u,hl,hu,by omega, fun j hj => ⟨by have := (hvals j hj).1; omega,
        by have := (hvals j hj).2; omega⟩⟩

private def flatFactor (M : ℕ) : ℝ := (4:ℝ)^20+(M:ℝ)^2
private def flatUpper (M : ℕ) : ℝ := (2:ℝ)^20+M

private theorem flatFactor_pos (M : ℕ) : 0 < flatFactor M := by
  unfold flatFactor
  positivity

private theorem flatUpper_nonneg (M : ℕ) : 0 ≤ flatUpper M := by
  unfold flatUpper
  positivity

private def FlatPairAt (M : ℕ) (δ η : ℝ) : Prop :=
  (∃ g, FlatLowerTest (3/2-δ) η (1/flatFactor M) (1/3) g) ∧
    ∀ k x, run (3/2-δ) (List.replicate k 0) tent x ≤ flatUpper M*Real.exp (η*k)

private theorem one_le_flatUpper (M : ℕ) : 1 ≤ flatUpper M := by
  have hm : (0:ℝ) ≤ M := Nat.cast_nonneg M
  unfold flatUpper
  norm_num
  linarith only [hm]

private theorem tent_le_upper {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgi : ∀ x, |x| ≤ 1 → 1 ≤ g x) (x : ℝ) : tent x ≤ g x := by
  by_cases hx : |x| ≤ 1
  · exact (max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)).trans (hgi x hx)
  · have hzero : tent x = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))
    rw [hzero]
    exact hg x

private theorem first_pair (M : ℕ) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/16777216) :
    FlatPairAt M δ (331/1000000) := by
  obtain ⟨lo,hi,_,_,_,hlo,hLoInt,hhi,hHiInt,_,hOp⟩ := FlatCompact.first_cell_tests h₀ h₁
  have hK : (4:ℝ)^20 ≤ flatFactor M := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨⟨lo, div_pos (by norm_num) (flatFactor_pos M), by norm_num, (fun x => (hlo x).1),
    ?_, Eventually.of_forall (fun x => (hOp x).1), ?_⟩, ?_⟩
  · apply Eventually.of_forall
    intro x
    rw [one_div_mul_eq_div, div_le_iff₀ (flatFactor_pos M)]
    have ht : tent x = FlatCompact.triangle x := rfl
    rw [ht, mul_comm]
    exact (hlo x).2.trans (mul_le_mul_of_nonneg_right hK (le_max_right _ _))
  · intro x hx
    have hx' : -(7/8:ℝ) < x ∧ x < 7/8 := by simpa only [mem_Ioo,neg_div] using hx
    exact hLoInt x (abs_lt.mpr hx').le
  · intro k x
    have ht (y : ℝ) : tent y ≤ (2:ℝ)^20*hi y := by
      apply tent_le_upper
      · intro z
        exact mul_nonneg (by positivity) (hhi z).1
      · intro z hz
        calc
          (1:ℝ) = 2^20*(1/2)^20 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (hHiInt z hz) (by positivity)
    have hrun := run_tent_le_of_upper_test (a:=(2:ℝ)^20) (B:=1) (h:=0)
      (by positivity) (Eventually.of_forall ht) (Eventually.of_forall (fun y => (hOp y).2))
      (Eventually.of_forall (fun y => (hhi y).2)) k x
    refine hrun.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [mul_one]
    unfold flatUpper
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem row_pair (M : ℕ) (r : Row) (lo hi : ℕ → ℕ) (hR : 0 < r.R)
    (he : r.R % 2 = 0) (hlo : LowerChecked r lo) (hhi : UpperChecked r hi) (hsize : r.R ≤ M)
    (hvals : ∀ j < r.R, lo j ≤ M ∧ hi j ≤ M) {δ η : ℝ}
    (hη : Zones η r.ppm) (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b)
    (hdlo : -(3/2:ℝ) ≤ δ) (hdhi : δ ≤ 3/2) :
    FlatPairAt M δ η := by
  let g := stepProfile r.R lo
  let upper := ArchivedCell.closedProfile r.R hi
  have hop := ArchivedCell.operator_bounds r lo hi hR he hlo hhi hη hδ hdlo hdhi
  have hlow : ∀ x, g x ≤ (M:ℝ)*r.R*FlatCompact.triangle x :=
    lower_tent_of_checked (B:=M) hR hlo (fun j hj => (hvals j hj).1)
  have hk : (M:ℝ)*r.R ≤ flatFactor M := by
    have hr' : (r.R:ℝ) ≤ M := by exact_mod_cast hsize
    calc
      _ ≤ (M:ℝ)*M := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg M)
      _ = (M:ℝ)^2 := by ring
      _ ≤ flatFactor M := le_add_of_nonneg_left (by positivity)
  refine ⟨⟨g, div_pos (by norm_num) (flatFactor_pos M), by norm_num, (fun x => stepProfile_nonneg ..),
    ?_, ?_, ?_⟩, ?_⟩
  · apply Eventually.of_forall
    intro x
    rw [one_div_mul_eq_div, div_le_iff₀ (flatFactor_pos M)]
    have ht : tent x = FlatCompact.triangle x := rfl
    rw [ht, mul_comm]
    exact (hlow x).trans (mul_le_mul_of_nonneg_right hk (le_max_right _ _))
  · filter_upwards [hop] with x hx
    exact hx.1
  · intro x hx
    have hx' : -(7/8:ℝ) < x ∧ x < 7/8 := by simpa only [mem_Ioo,neg_div] using hx
    exact (by norm_num : (1/3:ℝ) ≤ 1).trans (lower_one_le hR hlo (abs_lt.mpr hx'))
  · intro k x
    have hu := tent_le_upper (ArchivedCell.closedProfile_nonneg r.R hi)
      (fun _ => ArchivedCell.closedProfile_ge_one hR hhi)
    have hB (y : ℝ) : upper y ≤ flatUpper M := by
      unfold upper ArchivedCell.closedProfile
      split
      · exact one_le_flatUpper M
      · refine (stepProfile_le (R:=r.R) (v:=hi) (fun j hj => (hvals j hj).2) y).trans ?_
        unfold flatUpper
        exact le_add_of_nonneg_left (by positivity)
    have hop' : ∀ᵐ y : ℝ, tiltTransfer (3/2-δ) 0 upper y ≤ Real.exp η*upper y := by
      filter_upwards [hop] with y hy
      exact hy.2
    simpa only [one_mul] using run_tent_le_of_upper_test (a:=1) (h:=0) (by norm_num)
      (Eventually.of_forall (fun y => by simpa only [one_mul] using hu y)) hop'
      (Eventually.of_forall hB) k x

private theorem inner_pair {δ : ℝ}
    (M : ℕ) (hM : ∀ r ∈ innerRows.filter (fun r => decide (r ≠ firstFlatRow)),
      ∃ lo hi : ℕ → ℕ, LowerChecked r lo ∧ UpperChecked r hi ∧ r.R ≤ M ∧
        ∀ j < r.R, lo j ≤ M ∧ hi j ≤ M)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/8192) : FlatPairAt M δ (331/1000000) := by
  obtain ⟨r,hr,hR,he,hppm,hbox⟩ := innerCover h₀ h₁
  by_cases hfirst : r = firstFlatRow
  · apply first_pair M h₀
    subst r
    norm_num [firstFlatRow] at hbox
    linarith only [hbox.2]
  · have hmem : r ∈ innerRows.filter (fun r => decide (r ≠ firstFlatRow)) := by
      simp [hr,hfirst]
    obtain ⟨lo,hi,hlo,hhi,hsize,hvals⟩ := hM r hmem
    exact row_pair M r lo hi hR he hlo hhi hsize hvals
      (Or.inl ⟨rfl,hppm⟩) hbox (by linarith) (by linarith)

private theorem outer_pair {δ : ℝ} (M : ℕ)
    (hM : ∀ r ∈ outerRows, ∃ lo hi : ℕ → ℕ, LowerChecked r lo ∧ UpperChecked r hi ∧
      r.R ≤ M ∧ ∀ j < r.R, lo j ≤ M ∧ hi j ≤ M)
    (h₀ : 1/8192 ≤ δ) (h₁ : δ ≤ 19/92160) : FlatPairAt M δ (1802/1000000) := by
  obtain ⟨r,hr,hR,he,hppm,hbox⟩ := outerCover h₀ h₁
  obtain ⟨lo,hi,hlo,hhi,hsize,hvals⟩ := hM r hr
  exact row_pair M r lo hi hR he hlo hhi hsize hvals
    (Or.inr ⟨rfl,hppm⟩) hbox (by linarith) (by linarith)

private theorem endpoint_of_pair {a b : ℝ} {z : Zone} (M : ℕ)
    (hpair : ∀ U ∈ Icc (normShift a) (normShift b), FlatPairAt M (3/2-U) (endpointEta z)) :
    EndpointFlatInput a b z := by
  refine ⟨1/flatFactor M,1/3,flatUpper M,div_pos (by norm_num) (flatFactor_pos M),
    by norm_num,flatUpper_nonneg M, ?_, ?_⟩
  · intro U hu
    have he : (3:ℝ)/2-(3/2-U) = U := by ring
    simpa only [he] using (hpair U hu).1
  · intro U hu k x
    have he : (3:ℝ)/2-(3/2-U) = U := by ring
    simpa only [he] using (hpair U hu).2 k x

/-- Any checked chain of meshes beyond the analytic zero cell supplies the
inner endpoint test. The mesh may change between consecutive rows. -/
theorem endpointFlatInput_zone1_of_chain {rows : List Row} (hn : rows ≠ [])
    (hc : chain 330 (1/16777216) (1/8192) rows)
    (hrows : ∀ r ∈ rows, rawFlatRow r) :
    EndpointFlatInput (12287/12289) 1 zone1 := by
  obtain ⟨M,hM⟩ := rawRows_bounded rows hrows
  apply endpoint_of_pair M
  intro U hU
  have h₀ : 0 ≤ 3/2-U := by
    have h := hU.2
    norm_num [normShift] at h
    linarith only [h]
  have h₁ : 3/2-U ≤ 1/8192 := by
    have h := hU.1
    norm_num [normShift] at h
    linarith only [h]
  have hEta : endpointEta zone1 = (331/1000000 : ℝ) := by
    norm_num [endpointEta,zone1,Favard.BalancedSchedule.Q]
  rw [hEta]
  by_cases hsmall : 3/2-U ≤ 1/16777216
  · exact first_pair M h₀ hsmall
  · obtain ⟨r,hr,hR,he,hppm,hbox⟩ := chain_covers hn hc (δ:=3/2-U)
      (by simpa using (le_of_not_ge hsmall : (1/16777216:ℝ) ≤ 3/2-U))
      (by simpa using h₁)
    obtain ⟨lo,hi,hlo,hhi,hsize,hvals⟩ := hM r hr
    exact row_pair M r lo hi hR he hlo hhi hsize hvals
      (Or.inl ⟨rfl,hppm⟩) hbox (by linarith) (by linarith)

theorem endpointFlatInput_zone1_of_arithmetic (h : InnerFlatRemaining) :
    EndpointFlatInput (12287/12289) 1 zone1 := by
  have hrows : ∀ r ∈ innerRows.filter (fun r => decide (r ≠ firstFlatRow)), rawFlatRow r := by
    intro r hr
    have hm : r ∈ innerRows ∧ r ≠ firstFlatRow := by simpa using hr
    by_cases h31 : r = flatRow31
    · rw [h31]; exact flatRow31_checked
    · exact h r hm.1 hm.2 h31
  obtain ⟨M,hM⟩ := rawRows_bounded _ hrows
  apply endpoint_of_pair M
  intro U hU
  have h₀ : 0 ≤ 3/2-U := by
    have h := hU.2
    norm_num [normShift] at h
    linarith only [h]
  have h₁ : 3/2-U ≤ 1/8192 := by
    have h := hU.1
    norm_num [normShift] at h
    linarith only [h]
  convert inner_pair M hM h₀ h₁ using 1
  norm_num [endpointEta,zone1,Favard.BalancedSchedule.Q]

theorem endpointFlatInput_zone2_of_arithmetic (h : OuterFlatRemaining) :
    EndpointFlatInput (138221/138259) (12287/12289) zone2 := by
  have hrows : ∀ r ∈ outerRows, rawFlatRow r := by
    intro r hr
    by_cases h32 : r = flatRow32
    · rw [h32]; exact flatRow32_checked
    · by_cases h54 : r = flatRow54
      · rw [h54]; exact flatRow54_checked
      · exact h r hr h32 h54
  obtain ⟨M,hM⟩ := rawRows_bounded _ hrows
  apply endpoint_of_pair M
  intro U hU
  have h₀ : 1/8192 ≤ 3/2-U := by
    have h := hU.2
    norm_num [normShift] at h
    linarith only [h]
  have h₁ : 3/2-U ≤ 19/92160 := by
    have h := hU.1
    norm_num [normShift] at h
    linarith only [h]
  convert outer_pair M hM h₀ h₁ using 1
  norm_num [endpointEta,zone2,Favard.BalancedSchedule.Q]

#print axioms endpointFlatInput_zone1_of_arithmetic
#print axioms endpointFlatInput_zone2_of_arithmetic

end

end Favard.BalancedRows
