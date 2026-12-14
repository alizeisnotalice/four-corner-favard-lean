import Favard.TripleFreezeLinear
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Freezing all observed rows is an honest finite uniform conditional mixture.
The chosen angle is fixed on every fiber of the finite observation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry

def merge (j m l : ℕ) (u : Snapshot j m l) (τ : Omega) : Omega := fun i =>
  if hi : i.2 < lengthAt j m l i.1 then u ⟨i.1,⟨i.2,hi⟩⟩
  else τ (i.1,i.2-lengthAt j m l i.1)

theorem snapshot_merge (j m l : ℕ) (u : Snapshot j m l) (τ : Omega) :
    snapshot j m l (merge j m l u τ)=u := by
  funext ⟨r,i⟩
  simp [snapshot,readKey,merge,i.isLt]

theorem shifted_merge (j m l : ℕ) (u : Snapshot j m l) (τ : Omega) :
    shifted j m l (merge j m l u τ)=τ := by
  funext ⟨r,i⟩
  simp [shifted,merge]

theorem merge_recover (j m l : ℕ) (ω : Omega) :
    merge j m l (snapshot j m l ω) (shifted j m l ω)=ω := by
  funext ⟨r,i⟩
  by_cases hi : i < lengthAt j m l r
  · simp [hi,merge,snapshot,readKey]
  · simp [hi,merge,shifted,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem measurable_merge (j m l : ℕ) :
    Measurable (fun p : Snapshot j m l × Omega => merge j m l p.1 p.2) := by
  apply measurable_pi_iff.mpr
  rintro ⟨r,i⟩
  by_cases h : i < lengthAt j m l r
  · simp only [merge,dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [merge,dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

theorem integral_freeze (j m l : ℕ) (F : Omega → ℝ) (hF : Measurable F) (hi : Integrable F law) :
    (∫ ω, F ω ∂law) = (Fintype.card (Snapshot j m l) : ℝ)⁻¹*
      ∑ u : Snapshot j m l, ∫ τ, F (merge j m l u τ) ∂law := by
  let T (ω : Omega) := (snapshot j m l ω,shifted j m l ω)
  let K (p : Snapshot j m l × Omega) := F (merge j m l p.1 p.2)
  have hm : Measurable T := (measurable_snapshot ..).prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hk : Measurable K := hF.comp (measurable_merge ..)
  have hmap : law.map T=(uniformOn (univ : Set (Snapshot j m l))).prod law := law_snapshot_shifted ..
  have hint : Integrable K ((uniformOn (univ : Set (Snapshot j m l))).prod law) := by
    rw [← hmap,integrable_map_measure hk.aestronglyMeasurable hm.aemeasurable]
    simpa only [Function.comp_def,K,T,merge_recover] using hi
  calc
    _ = ∫ p, K p ∂law.map T := by rw [integral_map_of_stronglyMeasurable hm hk.stronglyMeasurable]; simp only [K,T,merge_recover]
    _ = _ := by
      rw [hmap,integral_prod K hint,integral_fintype .of_finite]
      simp only [Measure.real,uniformOn_univ,Measure.count_singleton,smul_eq_mul,
        one_div,ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum,K]

def closeRecord (G : Set ℝ) (C : ℝ) (j s : ℕ) : Set (Snapshot j (reveal s) (reveal s)) :=
  {u | ∃ η : Omega, snapshot j (reveal s) (reveal s) η=u ∧
      ∃ z ∈ G, |center j η-z| ≤ C*kernelScale (reveal s)}

theorem active_merge (G : Set ℝ) (C : ℝ) (j s : ℕ) (u : Snapshot j (reveal s) (reveal s))
    (τ : Omega) : merge j (reveal s) (reveal s) u τ ∈ Active G C j s ↔ u ∈ closeRecord G C j s := by
  simp only [Active,closeRecord,mem_ofPred_eq,snapshot_merge]

def readHeight (j m : ℕ) (u : Snapshot j m m) :=
  H (kernelScale (j+1)) (readStar j m u 0) (readStar j m u 1)

theorem starHeight_merge (j m : ℕ) (u : Snapshot j m m) (τ : Omega) :
    starHeight j m (merge j m m u τ)=readHeight j m u := by
  unfold starHeight readHeight
  rw [← star_read,← star_read,snapshot_merge]

def readR (j m : ℕ) (u : Snapshot j m m) :=
  r (kernelScale (j+1)) (readStar j m u 0) (readStar j m u 1)

theorem readR_bounds (j m : ℕ) (u : Snapshot j m m) :
    |kernelScale (j+1)*readR j m u-1| ∈ Icc (1/2:ℝ) 2 ∧
    |-readR j m u| ∈ Icc (1/2:ℝ) 2 := by
  let τ : Omega := fun _ => 0
  let ω := merge j m m u τ
  have hr : readR j m u = r (kernelScale (j+1)) (star j m ω 0) (star j m ω 1) := by
    unfold readR
    rw [← star_read, ← star_read]
    simp only [ω, snapshot_merge]
  have h := (variation_coefficients (scale_bounds j).1 (scale_bounds j).2
    (star_admissible j m ω 0) (star_admissible j m ω 1)).2
  rw [hr, ← neg_sub]
  exact h

def rotatedTerm (G : Set ℝ) (C : ℝ) (j s : ℕ) (u : Snapshot j (reveal s) (reveal s)) (τ : Omega) :=
  let m := reveal s
  let rr := readR j m u
  linearAt (goodAngle G C j s u) (kernelScale (j+1)*rr) rr (tail 0 τ 0) (tail 0 τ 1)

theorem linearAt_lipschitz {α r : ℝ} (hα : |1-α| ≤ 2) (hr : |r| ≤ 2) (a b : ℝ) {u v : Tail}
    (hu : u.Unit) (hv : v.Unit) :
    |linearAt a α r u v-linearAt b α r u v| ≤ 10*|a-b| := by
  have he : linearAt a α r u v-linearAt b α r u v =
      (b-a)*((u.V+v.V)-(1-α)*(u.U+v.U)-r*(u.W+v.W)) := by unfold linearAt mixed; ring
  have hadd {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) : |x+y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg hx.1 hy.1)]
    linarith [hx.2,hy.2]
  have hsub (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa using abs_sub_le x 0 y
  have hcoef : |(u.V+v.V)-(1-α)*(u.U+v.U)-r*(u.W+v.W)| ≤ 10 := by
    refine (hsub _ _).trans ((add_le_add_left (hsub _ _) _).trans ?_)
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2:ℝ)+2*2+2*2 := add_le_add (add_le_add (hadd hu.2.1 hv.2.1)
        (mul_le_mul hα (hadd hu.1 hv.1) (abs_nonneg _) (by norm_num)))
        (mul_le_mul hr (hadd hu.2.2 hv.2.2) (abs_nonneg _) (by norm_num))
      _ = 10 := by norm_num
  rw [he,abs_mul,abs_sub_comm b a,mul_comm 10]
  exact mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)

/-- Rotating to the selected original good angle preserves the O(d²) error on
every continuation of every active prefix, with a single constant. -/
theorem rotated_error {G : Set ℝ} {C : ℝ} {j s : ℕ} {u : Snapshot j (reveal s) (reveal s)}
    (ha : u ∈ closeRecord G C j s) (τ : Omega) :
    let m := reveal s
    let d := kernelScale m
    |height j (merge j m m u τ)-readHeight j m u-d*rotatedTerm G C j s u τ| ≤
      (6+10*(C+1))*d^2 := by
  let m := reveal s
  let d := kernelScale m
  let ω := merge j m m u τ
  let g := kernelScale (j+1)
  let X := star j m ω 0
  let Y := star j m ω 1
  let rr := r g X Y
  let z := starCenter j m ω
  let gz := goodAngle G C j s u
  have hd : 0 < d := kernelScale_pos m
  have hact : ω ∈ Active G C j s := (active_merge ..).mpr ha
  have hgood := (goodAngle_spec hact).2
  rw [snapshot_merge] at hgood
  have hR : readR j m u=rr := by
    change _ = r g (star j m (merge j m m u τ) 0) (star j m (merge j m m u τ) 1)
    rw [← star_read,← star_read,snapshot_merge]; rfl
  have hc := variation_coefficients (scale_bounds j).1 (scale_bounds j).2 (star_admissible j m ω 0) (star_admissible j m ω 1)
  have hα : |1-g*rr| ≤ 2 := by simpa only [abs_neg,rr,g,X,Y] using hc.2.1.2
  have hr : |rr| ≤ 2 := by simpa only [abs_neg,rr,g,X,Y] using hc.2.2.2
  let t0 := tail m ω 0
  let t1 := tail m ω 1
  have hlin := linearAt_lipschitz hα hr z gz (tail_unit m ω 0) (tail_unit m ω 1)
  have hrot : rotatedTerm G C j s u τ=linearAt gz (g*rr) rr t0 t1 := by
    dsimp only [rotatedTerm]
    rw [hR]
    change linearAt gz (g*rr) rr (tail 0 τ 0) (tail 0 τ 1) = _
    have ht (a : Fin 2) : tail 0 τ a=tail m ω a := by
      rw [← tail_restart j m ω a,shifted_merge]
    rw [ht 0,ht 1]
  have hbase : |height j ω-readHeight j m u-d*linearAt z (g*rr) rr t0 t1| ≤ 6*d^2 := by
    have h := (linearization j m ω).1
    rw [starHeight_merge] at h
    exact h
  dsimp only
  rw [hrot]
  change |height j ω-readHeight j m u-d*linearAt gz (g*rr) rr t0 t1| ≤ _
  let A := height j ω-readHeight j m u-d*linearAt z (g*rr) rr t0 t1
  let D := linearAt z (g*rr) rr t0 t1-linearAt gz (g*rr) rr t0 t1
  have he : height j ω-readHeight j m u-d*linearAt gz (g*rr) rr t0 t1 = A+d*D := by dsimp [A,D]; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos hd]
  have hD : |D| ≤ 10*((C+1)*d) := hlin.trans (mul_le_mul_of_nonneg_left hgood (by norm_num))
  calc
    _ ≤ 6*d^2+d*(10*((C+1)*d)) := add_le_add hbase (mul_le_mul_of_nonneg_left hD hd.le)
    _ = _ := by ring

end Favard.TripleFreeze
