import Favard.BalancedHistoryCheck
import Favard.BalancedHistoryLayers

/-! Pass from the archived contiguous mesh to the exceptional-set estimate. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard.BalancedSchedule

/-- Semantic coverage for an arbitrary threshold function, including values below
the first threshold. Strict lower boundaries avoid double counting adjacent layers. -/
theorem locateLayer {ls : List Layer} {k : Nat} (h : checkPartition k ls = true)
    (f : Nat → ℝ) {T : ℝ} (hleft : k = 0 ∨ f k < T) (hright : T ≤ f 1000000) :
    ∃ l ∈ ls, (l.left = 0 ∨ f l.left < T) ∧ T ≤ f l.right := by
  induction ls generalizing k with
  | nil =>
    have he : k=1000000 := by simpa [checkPartition] using h
    subst k
    rcases hleft with hf | hf
    · omega
    · exact (hright.not_gt hf).elim
  | cons l ls ih =>
    simp only [checkPartition,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases h with ⟨⟨he,_⟩,hh⟩
    by_cases hT : T ≤ f l.right
    · exact ⟨l,List.mem_cons_self,he ▸ hleft,hT⟩
    · obtain ⟨l',hl,hh'⟩ := ih hh (Or.inr (lt_of_not_ge hT))
      exact ⟨l',List.mem_cons_of_mem _ hl,hh'⟩

def threshold (rho w : ℝ) (k : Nat) : ℝ :=
  Real.exp (((k:ℝ)/1000000+(1033/1000:ℝ)*Real.log rho)*w/5)

/-- On each good layer its prefix and restart bounds suffice. The two independent
exception types are the discarded high-history set and one exceptional set per layer. -/
theorem tail_of_partition {a b rho w K H : ℝ} {j n : ℕ} (hjn : j ≤ n)
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hrho : 1 ≤ rho)
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hj : (j:ℝ) ≤ (1033/1000:ℝ)*w+1)
    (hfifth : (∫ t in Ioc a b, exteriorT j t^5) ≤ K*rho^j)
    (ls : List Layer) (hp : checkPartition 0 ls = true)
    (bad : Fin ls.length → Set ℝ)
    (hbad : ∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ H*Real.exp (-w))
    (restart : ∀ i : Fin ls.length, ∀ t ∈ Ioc a b, t ∉ bad i →
      (ls[i].left = 0 ∨ threshold rho w ls[i].left < exteriorT j t) →
      exteriorT j t ≤ threshold rho w ls[i].right →
      ∃ B : ℝ, 0 ≤ B ∧ (∀ k ∈ Finset.Icc j n, exteriorQ k n t ≤ B) ∧
        threshold rho w ls[i].right * B ≤ Real.exp (balancedHistoryM*w)) :
    (volume.restrict (Ioc a b)).real {t | Real.exp (balancedHistoryM*w) < exteriorT n t} ≤
      (K*rho+ls.length*H)*Real.exp (-w) := by
  let μ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let high := {t | threshold rho w 1000000 < exteriorT j t}
  have hhigh : μ.real high ≤ K*rho*Real.exp (-w) := by
    simpa [high,threshold,μ] using
      balancedHistory_fifth_markov (s:=1) ha hab hb hK hrho hj hfifth
  let tail := {t | Real.exp (balancedHistoryM*w) < exteriorT n t}
  have hsub : tail ∩ Ioc a b ⊆ high ∪ ⋃ i, bad i := by
    intro t ht
    by_contra hg
    have h₁ : t ∉ high := fun h => hg (Or.inl h)
    have h₂ (i : Fin ls.length) : t ∉ bad i := fun h => hg (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    obtain ⟨l,hl,hlo,hhi⟩ := locateLayer hp (threshold rho w) (Or.inl rfl)
      (show exteriorT j t ≤ threshold rho w 1000000 from le_of_not_gt h₁)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hl
    obtain ⟨B,hB,hR,hC⟩ := restart i t ht.2 (h₂ _) (by simpa [← hi] using hlo) (by simpa [← hi] using hhi)
    have h₃ : 1 ≤ threshold rho w l.right := by
      apply Real.one_le_exp (div_nonneg (mul_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (Real.log_nonneg hrho))) hw) (by norm_num))
    have hC' : threshold rho w l.right * B ≤ Real.exp (balancedHistoryM*w) := by
      simpa [← hi] using hC
    have hgt : Real.exp (balancedHistoryM*w) < exteriorT n t := ht.1
    exact hgt.not_ge ((balancedHistory_restart hjn (ha.trans ht.2.1) (ht.2.2.trans hb) h₃ hB hhi hR).trans hC')
  have he : μ.real tail = μ.real (tail ∩ Ioc a b) := by
    simp only [μ,measureReal_restrict_apply' measurableSet_Ioc,Set.inter_assoc,Set.inter_self]
  calc
    μ.real tail = μ.real (tail ∩ Ioc a b) := he
    _ ≤ μ.real (high ∪ ⋃ i, bad i) := measureReal_mono hsub
    _ ≤ μ.real high + μ.real (⋃ i, bad i) := measureReal_union_le _ _
    _ ≤ K*rho*Real.exp (-w)+∑ i : Fin ls.length, H*Real.exp (-w) :=
      add_le_add hhigh ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ => hbad i)))
    _ = _ := by simp [nsmul_eq_mul]; ring

end Favard.BalancedSchedule
