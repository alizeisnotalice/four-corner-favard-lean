import Favard.BalancedHistoryTransfer
import Favard.BalancedUpperMass

/-! The integer probability ceilings for the spatial splines bound the
actual normalized tilted law. -/
noncomputable section
namespace Favard.BalancedRows

theorem bracketPower_sound {k num den : Nat} {b : RootBox}
    (hn : 0 < num) (hd : 0 < den) (hb : bracketPower k num den b) :
    let p := ((num:ℝ)/den)^(-(k:ℝ)/192)
    (b.lo:ℝ)/decimalScale ≤ p ∧ p ≤ (b.hi:ℝ)/decimalScale := by
  let p := ((num:ℝ)/den)^(-(k:ℝ)/192)
  have hn' : (0:ℝ) < num := by exact_mod_cast hn
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  have hs : (0:ℝ)<decimalScale := by norm_num [decimalScale]
  have hp : 0 ≤ p := Real.rpow_nonneg (div_nonneg hn'.le hd'.le) _
  have he : p^192 = (den:ℝ)^k/(num:ℝ)^k := by
    dsimp only [p]
    have hbase := div_nonneg hn'.le hd'.le
    rw [←Real.rpow_natCast,←Real.rpow_mul hbase,
      show -(k:ℝ)/192*(↑(192:Nat):ℝ)=-(k:ℝ) by ring,
      Real.rpow_neg hbase,Real.rpow_natCast,div_pow,inv_div]
  obtain ⟨h₁,h₂⟩ := hb
  refine ⟨?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (div_nonneg (Nat.cast_nonneg _) hs.le) hp (by decide : 192 ≠ 0)).mp
    rw [div_pow,he]
    exact (div_le_div_iff₀ (pow_pos hs _) (pow_pos hn' _)).mpr (by exact_mod_cast h₁)
  · apply (pow_le_pow_iff_left₀ hp (div_nonneg (Nat.cast_nonneg _) hs.le) (by decide : 192 ≠ 0)).mp
    rw [div_pow,he]
    exact (div_le_div_iff₀ (pow_pos hn' _) (pow_pos hs _)).mpr (by exact_mod_cast h₂)

open Favard.BalancedSchedule

def rowDigitMass (row : UpperRow) (i j : Fin 3) : ℝ :=
  (if i=1 ∧ j=1 then row.origin else
    if i=1 ∨ j=1 then row.single else
    if i=j then row.same else row.opposite : ℕ)/ (1000000:ℝ)

/-- A verified row upper-bounds the probability of each actual digit pair. -/
theorem massCeilings_sound {row : UpperRow} {k : Nat} {b : MassBoxes}
    (h : massCeilings row k b) (i j : Fin 3) :
    tiltMass (-(k:ℤ)) i j ≤ rowDigitMass row i j := by
  let index : ℤ := -(k:ℤ)
  let e : ℝ := (index:ℝ)/192
  let A := (1/2:ℝ)^e
  let C := (5/4:ℝ)^e
  let B := (5/3:ℝ)^e
  let Z := 10*(b.half.lo:ℝ)+20*decimalScale+4*(b.fiveFourth.lo:ℝ)+6*(b.fiveThird.lo:ℝ)
  have he : e = -(k:ℝ)/192 := by simp [e,index]
  obtain ⟨ha,hc,hb,hEq,hEt,hOpp,hOri⟩ := h
  have hA : (b.half.lo:ℝ)/decimalScale ≤ A ∧ A ≤ (b.half.hi:ℝ)/decimalScale := by
    simpa [A,he] using bracketPower_sound (by decide : 0 < 1) (by decide : 0 < 2) ha
  have hC : (b.fiveFourth.lo:ℝ)/decimalScale ≤ C ∧ C ≤ (b.fiveFourth.hi:ℝ)/decimalScale := by
    simpa [C,he] using bracketPower_sound (by decide : 0 < 5) (by decide : 0 < 4) hc
  have hB : (b.fiveThird.lo:ℝ)/decimalScale ≤ B ∧ B ≤ (b.fiveThird.hi:ℝ)/decimalScale := by
    simpa [B,he] using bracketPower_sound (by decide : 0 < 5) (by decide : 0 < 3) hb
  have hs : (0:ℝ) < decimalScale := by norm_num [decimalScale]
  have hZ₀ : Z ≤ (40*tiltZ index)*decimalScale := by
    have ha' := (div_le_iff₀ hs).mp hA.1
    have hc' := (div_le_iff₀ hs).mp hC.1
    have hb' := (div_le_iff₀ hs).mp hB.1
    rw [tiltZ_formula]
    change Z ≤ 40*((10*A+20+4*C+6*B)/40)*decimalScale
    dsimp only [Z]
    linarith only [ha',hc',hb']
  have hZ₁ : 0 < 40*tiltZ index := mul_pos (by norm_num) (tiltZ_pos _)
  have hbound {x y m : ℝ} (hxy : x*(decimalScale:ℝ) ≤ y) (hym : 1000000*y ≤ m*Z)
      (hm : 0 ≤ m) : x/(40*tiltZ index) ≤ m/1000000 := by
    apply (div_le_div_iff₀ hZ₁ (by norm_num)).mpr
    apply (mul_le_mul_iff_of_pos_right hs).mp
    have hz := mul_le_mul_of_nonneg_left hZ₀ hm
    have hx := mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 1000000)
    linarith only [hz,hx,hym]
  have hA' : A*decimalScale ≤ b.half.hi := (le_div_iff₀ hs).mp hA.2
  have hC' : C*decimalScale ≤ b.fiveFourth.hi := (le_div_iff₀ hs).mp hC.2
  have hB' : B*decimalScale ≤ b.fiveThird.hi := (le_div_iff₀ hs).mp hB.2
  have hsame : 5*A/(40*tiltZ index) ≤ (row.same:ℝ)/1000000 :=
    hbound (y:=5*(b.half.hi:ℝ)) (by linarith only [hA'])
      (by unfold Z; rw [← mul_assoc (1000000:ℝ)]; exact_mod_cast hEq) (Nat.cast_nonneg _)
  have hsingle : 5/(40*tiltZ index) ≤ (row.single:ℝ)/1000000 :=
    hbound (y:=5*(decimalScale:ℝ)) (by rfl)
      (by unfold Z; exact_mod_cast hEt) (Nat.cast_nonneg _)
  have hopp : 2*C/(40*tiltZ index) ≤ (row.opposite:ℝ)/1000000 :=
    hbound (y:=2*(b.fiveFourth.hi:ℝ)) (by linarith only [hC'])
      (by unfold Z; rw [← mul_assoc (1000000:ℝ)]; exact_mod_cast hOpp) (Nat.cast_nonneg _)
  have horigin : 6*B/(40*tiltZ index) ≤ (row.origin:ℝ)/1000000 :=
    hbound (y:=6*(b.fiveThird.hi:ℝ)) (by linarith only [hB'])
      (by unfold Z; rw [← mul_assoc (1000000:ℝ)]; exact_mod_cast hOri) (Nat.cast_nonneg _)
  change tiltMass index i j ≤ _
  unfold rowDigitMass tiltMass tiltWeight baseMass tiltFactor
  split_ifs <;> try simp only [Real.one_rpow]
  · calc
      _ = 6*B/(40*tiltZ index) := by dsimp only [B]; field_simp [(tiltZ_pos index).ne'] <;> ring
      _ ≤ _ := horigin
  · calc
      _ = 5/(40*tiltZ index) := by field_simp [(tiltZ_pos index).ne'] <;> ring
      _ ≤ _ := hsingle
  · calc
      _ = 5*A/(40*tiltZ index) := by dsimp only [A]; field_simp [(tiltZ_pos index).ne'] <;> ring
      _ ≤ _ := hsame
  · calc
      _ = 2*C/(40*tiltZ index) := by dsimp only [C]; field_simp [(tiltZ_pos index).ne'] <;> ring
      _ ≤ _ := hopp

end Favard.BalancedRows
