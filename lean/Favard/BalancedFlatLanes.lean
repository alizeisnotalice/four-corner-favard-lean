import Favard.BalancedFlatPackedKernel
import Mathlib.Data.Nat.Bitwise
import Lean.Elab.Tactic.Omega

/-! Exact parallel comparisons of bounded natural-number digits. -/
namespace Favard.BalancedRows.FlatLanes

theorem guard_pos : 0 < guard := by decide
theorem base_pos : 0 < base := by decide
theorem base_two_guard : base = 2*guard := by decide

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n (fun j => f j + g j) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ih, Nat.mul_add]
    ac_rfl

theorem pack_smul (n c : Nat) (f : Nat → Nat) :
    pack n (fun j => c*f j) = c*pack n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih, Nat.mul_add]
    rw [Nat.mul_left_comm c base]

theorem pack_mono (n : Nat) {f g : Nat → Nat} (h : ∀ j < n, f j ≤ g j) :
    pack n f ≤ pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    exact Nat.add_le_add (h 0 (by omega)) (Nat.mul_le_mul_left base (ih (fun j hj => h (j+1) (by omega))))

theorem pack_congr (n : Nat) {f g : Nat → Nat} (h : ∀ j < n, f j = g j) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, h 0 (by omega), ih (fun j hj => h (j+1) (by omega))]

theorem pack_sub (n : Nat) {f g : Nat → Nat} (h : ∀ j < n, g j ≤ f j) :
    pack n f - pack n g = pack n (fun j => f j - g j) := by
  rw [Nat.sub_eq_iff_eq_add (pack_mono n h), ← pack_add]
  exact pack_congr n (fun j hj => (Nat.sub_add_cancel (h j hj)).symm)

theorem pack_low {n : Nat} {f : Nat → Nat} (h : f 0 < base) :
    pack (n+1) f % base = f 0 := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem pack_high {n : Nat} {f : Nat → Nat} (h : f 0 < base) :
    pack (n+1) f / base = pack n (fun j => f (j+1)) := by
  rw [pack, Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt h, Nat.zero_add]

theorem digit_pack (n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < base)
    (j : Nat) (hj : j < n) : digit (pack n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simpa [digit] using pack_low (n:=n) (hf 0 (by omega))
    | succ j =>
      unfold digit
      rw [Nat.pow_succ, Nat.mul_comm (base^j), ← Nat.div_div_eq_div_mul, pack_high (hf 0 (by omega))]
      change digit (pack n (fun j => f (j+1))) j = f (j+1)
      exact ih _ (fun i hi => hf (i+1) (by omega)) j (by omega)

theorem digit_and (a b j : Nat) : digit (a &&& b) j = digit a j &&& digit b j := by
  unfold digit
  simp only [base, ← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem pack_and (n : Nat) {a b : Nat → Nat}
    (ha : ∀ j < n, a j < base) (hb : ∀ j < n, b j < base) :
    pack n a &&& pack n b = pack n (fun j => a j &&& b j) := by
  induction n generalizing a b with
  | zero => simp [pack]
  | succ n ih =>
    have hab := Nat.and_lt_two_pow (a 0) (right := hb 0 (Nat.zero_lt_succ n))
    apply Nat.ext_div_mod (n:=base)
    · rw [show base = 2^80 by rfl, Nat.and_div_two_pow, ← show base = 2^80 by rfl,
        pack_high (ha 0 (Nat.zero_lt_succ n)), pack_high (hb 0 (Nat.zero_lt_succ n)),
        pack_high hab]
      exact ih (fun j hj => ha (j+1) (by omega)) (fun j hj => hb (j+1) (by omega))
    · rw [show base = 2^80 by rfl, Nat.and_mod_two_pow, ← show base = 2^80 by rfl,
        pack_low (ha 0 (Nat.zero_lt_succ n)), pack_low (hb 0 (Nat.zero_lt_succ n)), pack_low hab]

theorem laneMask_eq_pack (n : Nat) : laneMask n = pack n (fun _ => base-1) := by
  rw [laneMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  change base^n-1 = pack n (fun _ => base-1)
  apply Nat.sub_eq_of_eq_add'
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, pack, Nat.add_mul, Nat.one_mul, Nat.mul_comm (pack n (fun _ => base-1))]
    have h : base-1+1 = base := Nat.sub_add_cancel base_pos
    omega

theorem guards_eq_pack (n : Nat) : guards n = pack n (fun _ => guard) := by
  have he : laneMask n = (base-1) * pack n (fun _ => 1) := by
    rw [laneMask_eq_pack, ← pack_smul]
    simp only [Nat.mul_one]
  have h : 0 < base-1 := by decide
  rw [guards, he, Nat.mul_div_cancel_left _ h, ← pack_smul]
  simp only [Nat.mul_one]

theorem gather_eq (n stride step w : Nat) :
    gather stride step n w = pack n (fun j => (w / stride^(step*j)) % stride) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [gather, pack, ih, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    congr 2
    apply pack_congr
    intro j _
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm step]

theorem pack_snoc (n : Nat) (f : Nat → Nat) :
    pack (n+1) f = pack n f + base^n*f n := by
  induction n generalizing f with
  | zero => simp only [pack, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  | succ n ih =>
    rw [pack, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm base (base^n), ← Nat.pow_succ]
    change f 0 + (base*pack n (fun j => f (j+1)) + base^(n+1)*f (n+1)) =
      (f 0 + base*pack n (fun j => f (j+1))) + base^(n+1)*f (n+1)
    exact (Nat.add_assoc _ _ _).symm

theorem gatherReverse_eq (n stride step w acc : Nat) :
    gatherReverse stride step n w acc =
      pack n (fun j => (w / stride^(step*(n-1-j))) % stride) + base^n*acc := by
  induction n generalizing w acc with
  | zero => simp [gatherReverse, pack]
  | succ n ih =>
    rw [gatherReverse, ih, pack_snoc, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ]
    have he := pack_congr n (f:=fun j => (w / stride^step / stride^(step*(n-1-j))) % stride)
      (g:=fun j => (w / stride^(step*(n+1-1-j))) % stride)
      (fun j hj => by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm step, ← Nat.mul_succ]
        rw [show (n-1-j).succ = n+1-1-j by omega])
    rw [he, show n+1-1-n=0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    ac_rfl

theorem guard_and_iff (a : Nat) (ha : a < base) :
    a &&& guard = guard ↔ guard ≤ a := by
  have hpow : guard = 2^79 := rfl
  have hbit : a.testBit 79 = ((a / guard) % 2 != 0) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, ← hpow]
  have hh : a / guard < 2 := by
    apply (Nat.div_lt_iff_lt_mul guard_pos).mpr
    rwa [← base_two_guard]
  have han : a &&& guard = (a.testBit 79).toNat * guard := by
    rw [hpow, Nat.and_two_pow]
  rw [han, hbit]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hh) with h|h
  · have h' : a < guard := (Nat.div_eq_zero_iff.mp h).resolve_left (Nat.ne_of_gt guard_pos)
    have h'' : ¬ guard ≤ a := by omega
    have hg : guard ≠ 0 := Nat.ne_of_gt guard_pos
    simp only [h, show 0 % 2 = 0 by rfl, show (0 != 0) = false by rfl,
      Bool.toNat_false, Nat.zero_mul, h'', iff_false]
    exact Ne.symm hg
  · have h' : 1 * guard ≤ a := (Nat.le_div_iff_mul_le guard_pos).mp h.ge
    have h'' : guard ≤ a := by simpa only [Nat.one_mul] using h'
    simp only [h, show 1 % 2 = 1 by rfl, show (1 != 0) = true by rfl,
      Bool.toNat_true, Nat.one_mul, h'']

theorem compare_sound (n : Nat) (a b : Nat → Nat)
    (ha : ∀ j < n, a j < guard) (hb : ∀ j < n, b j < guard)
    (hcheck : compare n (pack n a) (pack n b) = true) :
    ∀ j < n, a j ≤ b j := by
  have hrearrange : pack n b+guards n-pack n a = pack n (fun j => b j+guard-a j) := by
    rw [guards_eq_pack, ← pack_add, pack_sub n (fun j hj => (Nat.le_of_lt (ha j hj)).trans (Nat.le_add_left _ _))]
  have hwidth (j : Nat) (hj : j < n) : b j + guard - a j < base := by
    rw [base_two_guard]
    have := hb j hj
    omega
  rw [compare, beq_iff_eq, hrearrange] at hcheck
  intro j hj
  have hd := congrArg (fun w => digit w j) hcheck
  have hg : digit (guards n) j = guard :=
    (congrArg (fun w => digit w j) (guards_eq_pack n)).trans (
      digit_pack n _ (fun _ _ => by rw [base_two_guard]; have := guard_pos; omega) j hj)
  rw [digit_and, hg, digit_pack n _ hwidth j hj] at hd
  have hx := (guard_and_iff _ (hwidth j hj)).mp hd
  have hya := ha j hj
  omega

theorem packedMin_eq (n : Nat) (a b : Nat → Nat)
    (ha : ∀ j < n, a j < guard) (hb : ∀ j < n, b j < guard) :
    packedMin n (pack n a) (pack n b) = pack n (fun j => min (a j) (b j)) := by
  have hg : guard < base := by rw [base_two_guard]; have := guard_pos; omega
  let c := fun j => b j + guard - a j
  let s := fun j => if a j ≤ b j then 1 else 0
  have hc (j : Nat) (hj : j < n) : c j < base := by
    dsimp [c]
    rw [base_two_guard]
    have := hb j hj
    omega
  have hs (j : Nat) (hj : j < n) : c j &&& guard = guard*s j := by
    have h := (guard_and_iff _ (hc j hj))
    have he : guard ≤ c j ↔ a j ≤ b j := by
      dsimp [c]
      have := ha j hj
      omega
    by_cases hab : a j ≤ b j
    · rw [show s j = 1 by exact ite_eq_left hab, Nat.mul_one]
      exact h.mpr (he.mpr hab)
    · have ht : c j &&& guard ≠ guard := fun h' => hab (he.mp (h.mp h'))
      have hf : (c j).testBit 79 = false := by
        apply Bool.eq_false_iff.mpr
        intro hx
        apply ht
        unfold guard
        simp only [Nat.and_two_pow, hx, Bool.toNat_true, Nat.one_mul]
      have hzero : c j &&& guard = 0 := by
        unfold guard
        simp only [Nat.and_two_pow, hf, Bool.toNat_false, Nat.zero_mul]
      rw [show s j = 0 by exact ite_eq_right hab, Nat.mul_zero, hzero]
  have hselect : ((pack n b+guards n-pack n a) &&& guards n) / guard = pack n s := by
    have hrearrange : pack n b+guards n-pack n a = pack n c := by
      rw [guards_eq_pack, ← pack_add,
        pack_sub n (fun j hj => (Nat.le_of_lt (ha j hj)).trans (Nat.le_add_left _ _))]
    rw [hrearrange, guards_eq_pack, pack_and n hc (fun _ _ => hg), pack_congr n hs,
      pack_smul, Nat.mul_div_cancel_left _ guard_pos]
  let select := fun j => (base-1)*s j
  have hselectb (j : Nat) : select j ≤ base-1 := by
    dsimp [select,s]
    split <;> simp
  have hbnd (j : Nat) : select j < base :=
    (hselectb j).trans_lt (Nat.sub_lt base_pos (by decide))
  rw [packedMin, hselect, Nat.mul_comm (pack n s), ← pack_smul, laneMask_eq_pack]
  change (pack n a &&& pack n select) + (pack n b &&& (pack n (fun _ => base-1) - pack n select)) = _
  rw [pack_sub n (fun j _ => hselectb j), pack_and n (fun j hj => (ha j hj).trans hg) (fun j _ => hbnd j),
    pack_and n (fun j hj => (hb j hj).trans hg) (fun j _ => (Nat.sub_le _ _).trans_lt
      (Nat.sub_lt base_pos (by decide))), ← pack_add]
  apply pack_congr
  intro j hj
  by_cases h : a j ≤ b j
  · simp only [select,s,ite_eq_left h,Nat.mul_one,Nat.sub_self,Nat.and_zero,Nat.add_zero,
      min_eq_left h]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ((ha j hj).trans hg)
  · simp only [select,s,ite_eq_right h,Nat.mul_zero,Nat.and_zero,Nat.zero_add,Nat.sub_zero,
      min_eq_right (Nat.le_of_not_ge h)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ((hb j hj).trans hg)

theorem packedMax_eq (n : Nat) (a b : Nat → Nat)
    (ha : ∀ j < n, a j < guard) (hb : ∀ j < n, b j < guard) :
    packedMax n (pack n a) (pack n b) = pack n (fun j => max (a j) (b j)) := by
  rw [packedMax, packedMin_eq n _ _ ha hb, ← pack_add,
    pack_sub n (fun j _ => (min_le_left _ _).trans (Nat.le_add_right _ _))]
  apply pack_congr
  intro j _
  rcases le_total (a j) (b j) with h|h
  · rw [min_eq_left h, max_eq_right h]
    omega
  · rw [min_eq_right h, max_eq_left h]
    omega

#print axioms compare_sound
#print axioms packedMin_eq

end Favard.BalancedRows.FlatLanes
