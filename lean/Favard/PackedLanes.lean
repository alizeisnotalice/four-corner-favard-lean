import Mathlib.Algebra.Order.Ring.Nat
import Lean.Elab.Tactic.Omega

/-! Natural-number arithmetic on fixed-width, low-lane-first packed vectors. -/

namespace Favard.PackedLanes

def lane (w x i : Nat) : Nat :=
  (x >>> (w*i)) % 2^w

abbrev Fits (w n x : Nat) : Prop := x < 2^(w*n)

/-- Specification for a vector represented in one natural number. -/
def pack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 2^w * pack w n (fun i => f (i+1))

theorem lane_zero (w x : Nat) : lane w x 0 = x % 2^w := by
  simp [lane, Nat.shiftRight_eq_div_pow]

theorem lane_succ (w x i : Nat) : lane w x (i+1) = lane w (x / 2^w) i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(w*i))]

theorem lane_lt (w x i : Nat) : lane w x i < 2^w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_fits {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^w) :
    Fits w n (pack w n f) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (f := fun i => f (i+1)) (fun i hi => hf _ (by omega))
    have h := hf 0 (by omega)
    unfold Fits at ht ⊢
    rw [Nat.mul_succ, Nat.pow_add]
    change f 0 + 2^w * pack w n (fun i => f (i+1)) < 2^(w*n) * 2^w
    rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
    rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

theorem lane_pack {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2^w)
    {i : Nat} (hi : i < n) : lane w (pack w n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [pack, lane_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 hi)]
    | succ i =>
      rw [pack, lane_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add]
      exact ih (fun j hj => hf _ (by omega)) (by omega)

theorem pack_lanes {w n x : Nat} (hx : Fits w n x) :
    pack w n (lane w x) = x := by
  induction n generalizing x with
  | zero =>
    have h : x < 1 := by simpa using hx
    simp [pack, show x = 0 by omega]
  | succ n ih =>
    have hx' : Fits w n (x / 2^w) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rwa [← Nat.pow_add, ← Nat.mul_succ]
    simp only [pack, lane_zero, lane_succ]
    rw [ih hx', Nat.mod_add_div]

theorem pack_congr (w n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega), ih (fun i hi => h _ (by omega))]

theorem ext {w n x y : Nat} (hx : Fits w n x) (hy : Fits w n y)
    (h : ∀ i < n, lane w x i = lane w y i) : x = y :=
  (pack_lanes hx).symm.trans ((pack_congr w n h).trans (pack_lanes hy))

theorem pack_add (w n : Nat) (f g : Nat → Nat) :
    pack w n f + pack w n g = pack w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ← ih, Nat.mul_add]; ac_rfl

theorem pack_scale (w n c : Nat) (f : Nat → Nat) :
    c * pack w n f = pack w n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ← ih, Nat.mul_add]
    rw [Nat.mul_left_comm c]

theorem pack_sub (w n : Nat) (f g : Nat → Nat) (h : ∀ i < n, g i ≤ f i) :
    pack w n f - pack w n g = pack w n (fun i => f i - g i) := by
  have hh : pack w n (fun i => f i - g i) + pack w n g = pack w n f := by
    rw [pack_add]
    exact pack_congr w n (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem lane_and (w x y i : Nat) :
    lane w (x &&& y) i = lane w x i &&& lane w y i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem lane_or (w x y i : Nat) :
    lane w (x ||| y) i = lane w x i ||| lane w y i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem lane_xor (w x y i : Nat) :
    lane w (x ^^^ y) i = lane w x i ^^^ lane w y i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem lane_testBit (w x i t : Nat) (ht : t < w) :
    (lane w x i).testBit t = x.testBit (w*i+t) := by
  simp [lane, Nat.testBit_mod_two_pow, ht]

theorem fits_add {w n x y : Nat} (hx : Fits w n x) (hy : Fits w n y)
    (h : ∀ i < n, lane w x i + lane w y i < 2^w) : Fits w n (x+y) := by
  rw [← pack_lanes hx, ← pack_lanes hy, pack_add]
  exact pack_fits h

theorem lane_add {w n x y : Nat} (hx : Fits w n x) (hy : Fits w n y)
    (h : ∀ i < n, lane w x i + lane w y i < 2^w) {i : Nat} (hi : i < n) :
    lane w (x+y) i = lane w x i + lane w y i := by
  conv_lhs => rw [← pack_lanes hx, ← pack_lanes hy, pack_add]
  exact lane_pack h hi

theorem fits_scale {w n c x : Nat} (hx : Fits w n x)
    (h : ∀ i < n, c * lane w x i < 2^w) : Fits w n (c*x) := by
  rw [← pack_lanes hx, pack_scale]
  exact pack_fits h

theorem lane_scale {w n c x : Nat} (hx : Fits w n x)
    (h : ∀ i < n, c * lane w x i < 2^w) {i : Nat} (hi : i < n) :
    lane w (c*x) i = c * lane w x i := by
  conv_lhs => rw [← pack_lanes hx, pack_scale]
  exact lane_pack h hi

theorem fits_sub {w n x y : Nat} (hx : Fits w n x) : Fits w n (x-y) :=
  (Nat.sub_le x y).trans_lt hx

theorem lane_sub {w n x y : Nat} (hx : Fits w n x) (hy : Fits w n y)
    (h : ∀ i < n, lane w y i ≤ lane w x i) {i : Nat} (hi : i < n) :
    lane w (x-y) i = lane w x i - lane w y i := by
  conv_lhs => rw [← pack_lanes hx, ← pack_lanes hy, pack_sub w n _ _ h]
  exact lane_pack (fun j _ => (Nat.sub_le (lane w x j) (lane w y j)).trans_lt (lane_lt ..)) hi

/-- One low bit in each lane, computed by the geometric series formula. -/
def ones (w n : Nat) : Nat := (2^(w*n)-1)/(2^w-1)

private theorem pow_sub_one_pos {w : Nat} (hw : 0 < w) : 0 < 2^w - 1 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w by omega)
  omega

private theorem pack_full (w n : Nat) :
    pack w n (fun _ => 2^w - 1) = 2^(w*n) - 1 := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_sub_one]
    have h := Nat.le_mul_of_pos_right (2^w) (Nat.two_pow_pos (w*n))
    have hp := Nat.two_pow_pos w
    rw [Nat.mul_comm (2^(w*n))]
    omega

theorem ones_eq_pack {w : Nat} (hw : 0 < w) (n : Nat) :
    ones w n = pack w n (fun _ => 1) := by
  apply Nat.div_eq_of_eq_mul_right (pow_sub_one_pos hw)
  rw [pack_scale]
  simpa using (pack_full w n).symm

theorem fits_ones {w : Nat} (hw : 0 < w) (n : Nat) : Fits w n (ones w n) := by
  rw [ones_eq_pack hw]
  exact pack_fits (fun _ _ => by have := pow_sub_one_pos hw; omega)

theorem lane_ones {w n i : Nat} (hw : 0 < w) (hi : i < n) : lane w (ones w n) i = 1 := by
  rw [ones_eq_pack hw]
  exact lane_pack (fun _ _ => by have := pow_sub_one_pos hw; omega) hi

/-- A constant vector, with each entry replicated over all lanes. -/
def constant (w n a : Nat) : Nat := a * ones w n

theorem fits_constant {w n a : Nat} (hw : 0 < w) (ha : a < 2^w) :
    Fits w n (constant w n a) := by
  rw [constant, ones_eq_pack hw, pack_scale]
  exact pack_fits (fun _ _ => by simpa using ha)

theorem lane_constant {w n a i : Nat} (hw : 0 < w) (ha : a < 2^w) (hi : i < n) :
    lane w (constant w n a) i = a := by
  rw [constant, ones_eq_pack hw, pack_scale]
  simpa using (lane_pack (w := w) (f := fun _ => a * 1) (fun _ _ => by simpa using ha) hi)

/-- Test that every lane occupies only its lowest `width` bits. -/
def allLt (w n a width : Nat) : Bool := (a &&& constant w n (2^width-1)) == a

theorem allLt_sound {w n a width : Nat} (hw : 0 < w) (hk : width ≤ w)
    (h : allLt w n a width = true) {i : Nat} (hi : i < n) : lane w a i < 2^width := by
  have hp : 2^width - 1 < 2^w :=
    (by have := Nat.two_pow_pos width; omega : 2^width - 1 < 2^width).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  have he : a &&& constant w n (2^width-1) = a := eq_of_beq h
  have hl := congrArg (fun x => lane w x i) he
  rw [lane_and, lane_constant hw hp hi, Nat.and_two_pow_sub_one_eq_mod] at hl
  rw [← hl]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Keep each lane whose low bit is set in `bits`. -/
def select (w a bits : Nat) : Nat := a &&& (bits * (2^w-1))

private theorem lane_bitMask {w n b k i : Nat} (hk : k < w) (hi : i < n) :
    lane w ((b >>> k) &&& ones w n) i = ((lane w b i).testBit k).toNat := by
  rw [lane_and, lane_ones (by omega) hi, Nat.and_one_is_mod]
  have he := Nat.toNat_testBit (lane w (b >>> k) i) 0
  rw [lane_testBit w (b >>> k) i 0 (by omega), Nat.testBit_shiftRight,
    Nat.add_zero, Nat.add_comm k, ← lane_testBit w b i k hk] at he
  simpa using he.symm

private theorem lane_bitMask_le {w n b k i : Nat} (hk : k < w) (hi : i < n) :
    lane w ((b >>> k) &&& ones w n) i ≤ 1 := by
  rw [lane_bitMask hk hi]
  cases (lane w b i).testBit k <;> decide

private theorem widen_eq_pack {w n bits : Nat} (hb : Fits w n bits) :
    bits * (2^w-1) = pack w n (fun i => (2^w-1) * lane w bits i) := by
  conv_lhs => rw [Nat.mul_comm, ← pack_lanes hb, pack_scale]

private theorem widen_lane {w n bits i : Nat} (hb : Fits w n bits)
    (h : ∀ j < n, lane w bits j ≤ 1) (hi : i < n) :
    lane w (bits * (2^w-1)) i = (2^w-1) * lane w bits i := by
  conv_lhs => rw [widen_eq_pack hb]
  exact lane_pack (fun j hj =>
    (Nat.mul_le_mul_left _ (h j hj)).trans_lt (by have := Nat.two_pow_pos w; omega)) hi

private theorem fits_bitMask {w n b k : Nat} (hw : 0 < w) :
    Fits w n ((b >>> k) &&& ones w n) :=
  Nat.and_le_right.trans_lt (fits_ones hw n)

private theorem lane_select {w n a b k i : Nat} (hk : k < w) (hi : i < n) :
    lane w (select w a ((b >>> k) &&& ones w n)) i =
      lane w a i * ((lane w b i).testBit k).toNat := by
  rw [select, lane_and, widen_lane (fits_bitMask (by omega)) (fun j hj => lane_bitMask_le hk hj) hi,
    lane_bitMask hk hi]
  cases (lane w b i).testBit k <;> simp [Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt ..)]

def mulBits (w n a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mulBits w n a b k + (select w a ((b >>> k) &&& ones w n) <<< k)

private theorem mod_pow_succ (x k : Nat) :
    x % 2^(k+1) = x % 2^k + 2^k * (x.testBit k).toNat := by
  rw [Nat.toNat_testBit, Nat.mod_pow_succ]

private theorem pack_zero (w n : Nat) : pack w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

private theorem mulBits_eq_pack {w n a b k : Nat} (ha : Fits w n a) (hk : k ≤ w) :
    mulBits w n a b k = pack w n (fun i => lane w a i * (lane w b i % 2^k)) := by
  induction k with
  | zero => simp [mulBits, Nat.mod_one, pack_zero]
  | succ k ih =>
    have hselect : Fits w n (select w a ((b >>> k) &&& ones w n)) :=
      Nat.and_le_left.trans_lt ha
    rw [mulBits, ih (by omega), Nat.shiftLeft_eq, Nat.mul_comm _ (2^k),
      ← pack_lanes hselect, pack_scale, pack_add]
    apply pack_congr
    intro i hi
    rw [lane_select (by omega) hi, mod_pow_succ, Nat.mul_add, Nat.mul_left_comm (2^k)]

theorem fits_mulBits {w n a b k : Nat} (ha : Fits w n a) (hk : k ≤ w)
    (h : ∀ i < n, lane w a i * lane w b i < 2^w) : Fits w n (mulBits w n a b k) := by
  rw [mulBits_eq_pack ha hk]
  exact pack_fits (fun i hi => (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans_lt (h i hi))

theorem lane_mulBits {w n a b k : Nat} (ha : Fits w n a) (hk : k ≤ w)
    (h : ∀ i < n, lane w a i * lane w b i < 2^w) {i : Nat} (hi : i < n) :
    lane w (mulBits w n a b k) i = lane w a i * (lane w b i % 2^k) := by
  rw [mulBits_eq_pack ha hk]
  exact lane_pack (fun j hj => (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans_lt (h j hj)) hi

/-- Consecutive lanes beginning at `start`. -/
def window (w n a start : Nat) : Nat := (a >>> (w*start)) % 2^(w*n)

theorem fits_window (w n a start : Nat) : Fits w n (window w n a start) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lane_window {w n a start i : Nat} (hi : i < n) :
    lane w (window w n a start) i = lane w a (start+i) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w
  · have hj : w*i+t < w*n := calc
      _ < w*i+w := Nat.add_lt_add_left ht _
      _ = w*(i+1) := (Nat.mul_succ ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    simp only [lane_testBit _ _ _ _ ht, window, Nat.testBit_mod_two_pow, hj,
      decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc]
  · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    all_goals exact (lane_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def guard (w n : Nat) : Nat := ones w n <<< (w-1)

private theorem two_pow_pred (hw : 0 < w) : 2^w = 2^(w-1) * 2 := by
  conv_lhs => rw [show w = (w-1)+1 by omega, Nat.pow_succ]

private theorem guard_eq_pack {w : Nat} (hw : 0 < w) (n : Nat) :
    guard w n = pack w n (fun _ => 2^(w-1)) := by
  rw [guard, Nat.shiftLeft_eq, Nat.mul_comm, ones_eq_pack hw, pack_scale]
  simp

private theorem fits_guard {w : Nat} (hw : 0 < w) (n : Nat) : Fits w n (guard w n) := by
  rw [guard_eq_pack hw]
  apply pack_fits
  intro i hi
  rw [two_pow_pred hw]
  have := Nat.two_pow_pos (w-1)
  omega

private theorem lane_guard {w n i : Nat} (hw : 0 < w) (hi : i < n) :
    lane w (guard w n) i = 2^(w-1) := by
  rw [guard_eq_pack hw]
  apply lane_pack _ hi
  intro j hj
  rw [two_pow_pred hw]
  have := Nat.two_pow_pos (w-1)
  omega

/-- Inputs that leave the top bit of every lane free for a guard. -/
abbrev BelowGuard (w n a : Nat) : Prop := ∀ i < n, lane w a i < 2^(w-1)

private theorem guardedSub_eq_pack {w n a b : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hgb : BelowGuard w n b) :
    a + guard w n - b = pack w n (fun i => lane w a i + 2^(w-1) - lane w b i) := by
  conv_lhs => rw [← pack_lanes ha, guard_eq_pack hw, pack_add, ← pack_lanes hb]
  exact pack_sub _ _ _ _ (fun i hi => by have := hgb i hi; omega)

private theorem lane_guardedSub {w n a b i : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (hi : i < n) : lane w (a + guard w n - b) i = lane w a i + 2^(w-1) - lane w b i := by
  rw [guardedSub_eq_pack hw ha hb hgb]
  apply lane_pack _ hi
  intro j hj
  rw [two_pow_pred hw]
  have := hga j hj
  omega

private theorem guardBit_ge {w n a b i : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (hi : i < n) : (lane w (a + guard w n - b) i).testBit (w-1) =
      decide (lane w b i ≤ lane w a i) := by
  have h := hga i hi
  by_cases hab : lane w b i ≤ lane w a i
  · simp only [hab, decide_true]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    · rw [lane_guardedSub hw ha hb hga hgb hi]
      omega
    · simpa [show w - 1 + 1 = w by omega] using lane_lt w (a + guard w n - b) i
  · simp only [hab, decide_false]
    apply Nat.testBit_lt_two_pow
    rw [lane_guardedSub hw ha hb hga hgb hi]
    have := Nat.two_pow_pos (w-1)
    omega

/-- Test lane-wise `a ≤ b` with one guarded subtraction. -/
def leAll (w n a b : Nat) : Bool := ((b + guard w n - a) &&& guard w n) == guard w n

theorem leAll_sound {w n a b : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (h : leAll w n a b = true) {i : Nat} (hi : i < n) : lane w a i ≤ lane w b i := by
  have he : (b + guard w n - a) &&& guard w n = guard w n := eq_of_beq h
  have ht := congrArg (fun x => (lane w x i).testBit (w-1)) he
  change (lane w ((b + guard w n - a) &&& guard w n) i).testBit (w-1) =
    (lane w (guard w n) i).testBit (w-1) at ht
  rw [lane_and, lane_guard hw hi, Nat.testBit_and, Nat.testBit_two_pow_self,
    Bool.and_true, guardBit_ge hw hb ha hgb hga hi] at ht
  exact of_decide_eq_true ht

def geMask (w n a b : Nat) : Nat :=
  (((a + guard w n - b) >>> (w-1)) &&& ones w n) * (2^w-1)

private theorem lane_geMask {w n a b i : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (hi : i < n) : lane w (geMask w n a b) i =
      if lane w b i ≤ lane w a i then 2^w-1 else 0 := by
  have hk : w-1 < w := by omega
  rw [geMask, widen_lane (fits_bitMask hw) (fun j hj => lane_bitMask_le hk hj) hi,
    lane_bitMask hk hi, guardBit_ge hw ha hb hga hgb hi]
  split <;> simp_all

def minVec (w n a b : Nat) : Nat :=
  let m := geMask w n a b
  (b &&& m) ||| (a ^^^ (a &&& m))

def maxVec (w n a b : Nat) : Nat :=
  let m := geMask w n a b
  (a &&& m) ||| (b ^^^ (b &&& m))

theorem fits_minVec {w n a b : Nat} (ha : Fits w n a) (hb : Fits w n b) :
    Fits w n (minVec w n a b) :=
  Nat.or_lt_two_pow (Nat.and_le_left.trans_lt hb)
    (Nat.xor_lt_two_pow ha (Nat.and_le_left.trans_lt ha))

theorem fits_maxVec {w n a b : Nat} (ha : Fits w n a) (hb : Fits w n b) :
    Fits w n (maxVec w n a b) :=
  Nat.or_lt_two_pow (Nat.and_le_left.trans_lt ha)
    (Nat.xor_lt_two_pow hb (Nat.and_le_left.trans_lt hb))

theorem lane_minVec {w n a b i : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (hi : i < n) : lane w (minVec w n a b) i = min (lane w a i) (lane w b i) := by
  simp only [minVec, lane_or, lane_xor, lane_and, lane_geMask hw ha hb hga hgb hi]
  split
  · rw [min_eq_right ‹_›]
    simp [Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt ..)]
  · rw [min_eq_left (by omega)]
    simp

theorem lane_maxVec {w n a b i : Nat} (hw : 0 < w)
    (ha : Fits w n a) (hb : Fits w n b) (hga : BelowGuard w n a) (hgb : BelowGuard w n b)
    (hi : i < n) : lane w (maxVec w n a b) i = max (lane w a i) (lane w b i) := by
  simp only [maxVec, lane_or, lane_xor, lane_and, lane_geMask hw ha hb hga hgb hi]
  split
  · rw [max_eq_left ‹_›]
    simp [Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt ..)]
  · rw [max_eq_right (by omega)]
    simp

end Favard.PackedLanes
