import Favard.BalancedUpperVals

/-! Exact integer power brackets supporting the three negative-index
probability ceilings used by the upper splines. -/
namespace Favard.BalancedRows

structure RootBox where
  lo : Nat
  hi : Nat

structure MassBoxes where
  half : RootBox
  fiveFourth : RootBox
  fiveThird : RootBox

def decimalScale : Nat := 10^20

def bracketPower (k num den : Nat) (r : RootBox) : Prop :=
  r.lo^192 * num^k ≤ den^k * decimalScale^192 ∧
    den^k * decimalScale^192 ≤ r.hi^192 * num^k

instance (k num den : Nat) (r : RootBox) : Decidable (bracketPower k num den r) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _))

def massCeilings (row : UpperRow) (k : Nat) (b : MassBoxes) : Prop :=
  let zlo := 10*b.half.lo + 20*decimalScale + 4*b.fiveFourth.lo + 6*b.fiveThird.lo
  bracketPower k 1 2 b.half ∧ bracketPower k 5 4 b.fiveFourth ∧ bracketPower k 5 3 b.fiveThird ∧
    1000000*5*b.half.hi ≤ row.same*zlo ∧
    1000000*5*decimalScale ≤ row.single*zlo ∧
    1000000*2*b.fiveFourth.hi ≤ row.opposite*zlo ∧
    1000000*6*b.fiveThird.hi ≤ row.origin*zlo

instance (row : UpperRow) (k : Nat) (b : MassBoxes) : Decidable (massCeilings row k b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _))

def mass144 : MassBoxes :=
  ⟨⟨168179283050742908606, 168179283050742908607⟩,
    ⟨84589701075245129562, 84589701075245129563⟩,
    ⟨68173161988049962110, 68173161988049962111⟩⟩

def mass120 : MassBoxes :=
  ⟨⟨154221082540794082361, 154221082540794082362⟩,
    ⟨86982371041639273690, 86982371041639273691⟩,
    ⟨72668221532939419967, 72668221532939419968⟩⟩

def mass72 : MassBoxes :=
  ⟨⟨129683955465100966593, 129683955465100966594⟩,
    ⟨91972659565354056125, 91972659565354056126⟩,
    ⟨82567040632476323548, 82567040632476323549⟩⟩

theorem mass144_checked : massCeilings row144 144 mass144 := by decide
theorem mass120_checked : massCeilings row120 120 mass120 := by decide
theorem mass72_checked : massCeilings row72 72 mass72 := by decide

#print axioms mass144_checked
#print axioms mass120_checked
#print axioms mass72_checked

end Favard.BalancedRows
