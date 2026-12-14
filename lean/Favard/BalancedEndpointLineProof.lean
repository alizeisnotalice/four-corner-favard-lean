import Favard.BalancedHistoryLineCap

/-! Extract the affine crossings and rounding from a line-cap check. -/
namespace Favard.BalancedSchedule

set_option maxHeartbeats 100000

/-- Which increasing line is chosen, with its intercept and slope on the same
integer mesh as the law enclosure. -/
def endpointLineCoefficients (logs : Array (Array Nat)) (z : Zone)
    (left h code : Nat) : Option (Nat × Nat) := do
  if code = 0 then pure (0, upperNu z h)
  else if code = 1 then pure ((1000000-left)*millionth,0)
  else do
    guard (4 ≤ code && code ≤ 12 && h < 3)
    let row ← logs[h]?
    let val ← row[code-4]?
    pure (ceilDiv ((1000000-left)*millionth) code, ceilDiv val code)

private theorem guard_bind_some {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {r : α} :
    ((guard p : Option Unit) >>= f) = some r ↔ p ∧ f () = some r := by
  by_cases hp : p <;> simp [guard,hp]

/-- An accepted line cap gives a crossing time where the short decay line
and, for long runs, the moved-prefix decay line lie below the selected cap. -/
theorem endpoint_lineCap_covers {op : Array Law} {logs : Array (Array Nat)} {z : Zone}
    {left h code cap : Nat} {long : Bool} (hcap : lineCap op logs z left h code long = some cap) :
    ∃ (law : Law) (a v t : ℕ), op[h]? = some law ∧ endpointLineCoefficients logs z left h code = some (a,v) ∧
      0 < upperNu z h ∧ upperNu z h < law.d ∧ left ≤ 1000000 ∧ 2*a < Q ∧
      1/2-((law.d:ℝ)/Q)*((t:ℝ)/Q) ≤ (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q) ∧
      (long = true → (1-((law.d:ℝ)/Q+(upperNu z h:ℝ)/Q)*(1033/1000:ℝ)-
        ((law.d:ℝ)/Q-(upperNu z h:ℝ)/Q)*((t:ℝ)/Q))/2 ≤
          (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q)) ∧
      (a:ℝ)/Q+((v:ℝ)/Q)*((t:ℝ)/Q) ≤ (cap:ℝ)/Q := by
  let nu := upperNu z h
  have heq : lineCap op logs z left h code long = (do
    let law ← op[h]?
    guard (0 < nu && nu < law.d && left ≤ 1000000)
    let (a,v) ← endpointLineCoefficients logs z left h code
    guard (2*a < Q)
    let t₁ := ceilDiv ((Q/2-a)*Q) (v+law.d)
    let t₂ := ceilDiv ((1000*Q-1033*(law.d+nu)-2000*a)*Q) (1000*(2*v+law.d-nu))
    let t := if long then max t₁ t₂ else t₁
    return a+ceilDiv (v*t) Q) := by
    rcases eq_or_ne code 0 with rfl | h₀
    · rfl
    rcases eq_or_ne code 1 with rfl | h₁
    · rfl
    simp only [lineCap,endpointLineCoefficients,nu,ite_eq_right h₀,ite_eq_right h₁]
    simp only [bind_assoc,pure_bind]
  rw [heq] at hcap
  cases hop : op[h]? with
  | none => simp [hop] at hcap
  | some law =>
    rw [hop] at hcap
    simp only [bind,Option.bind] at hcap
    obtain ⟨hguard,hcap⟩ := guard_bind_some.mp hcap
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hguard
    obtain ⟨⟨hnu,hnud⟩,hleft⟩ := hguard
    cases hcoe : endpointLineCoefficients logs z left h code with
    | none => simp [hcoe] at hcap
    | some av =>
      obtain ⟨a,v⟩ := av
      rw [hcoe] at hcap
      obtain ⟨ha,hcap⟩ := guard_bind_some.mp hcap
      let t₁ := ceilDiv ((Q/2-a)*Q) (v+law.d)
      let t₂ := ceilDiv ((1000*Q-1033*(law.d+nu)-2000*a)*Q) (1000*(2*v+law.d-nu))
      let t := if long then max t₁ t₂ else t₁
      have hce : a+ceilDiv (v*t) Q = cap := Option.some.inj hcap
      have h₁ : t₁ ≤ t := by cases long <;> simp [t]
      have h₂ (hl : long = true) : t₂ ≤ t := by simp [t,hl]
      refine ⟨law,a,v,t,rfl,rfl,hnu,hnud,hleft,ha,rounded_line_short (hnu.trans hnud) ha h₁,
        fun hl => rounded_line_long hnud (h₂ hl),?_⟩
      rw [← hce]
      exact rounded_line_cost a v t

/-- The selected line is one of the three cases in the paper's pointwise
upper estimate. In the moment case the denominator is exactly the moment order. -/
theorem endpoint_lineCoefficients_cases {logs : Array (Array Nat)} {z : Zone}
    {left h code a v : Nat} (hc : endpointLineCoefficients logs z left h code = some (a,v)) :
    (code = 0 ∧ a = 0 ∧ v = upperNu z h) ∨
      (code = 1 ∧ a = (1000000-left)*millionth ∧ v = 0) ∨
      (4 ≤ code ∧ code ≤ 12 ∧ h < 3 ∧
        ∃ row val, logs[h]? = some row ∧ row[code-4]? = some val ∧
          a = ceilDiv ((1000000-left)*millionth) code ∧ v = ceilDiv val code) := by
  by_cases h₀ : code = 0
  · have hc' : (0,upperNu z h) = (a,v) := Option.some.inj (by simpa [endpointLineCoefficients,h₀] using hc)
    exact Or.inl ⟨h₀,(congrArg Prod.fst hc').symm,(congrArg Prod.snd hc').symm⟩
  by_cases h₁ : code = 1
  · have hc' : ((1000000-left)*millionth,0) = (a,v) :=
      Option.some.inj (by simpa [endpointLineCoefficients,h₀,h₁] using hc)
    exact Or.inr (Or.inl ⟨h₁,(congrArg Prod.fst hc').symm,(congrArg Prod.snd hc').symm⟩)
  have hc' : ((do
    guard (4 ≤ code && code ≤ 12 && h < 3)
    let row ← logs[h]?
    let val ← row[code-4]?
    pure (ceilDiv ((1000000-left)*millionth) code, ceilDiv val code)) : Option (Nat × Nat)) =
      some (a,v) := by simpa [endpointLineCoefficients,h₀,h₁] using hc
  obtain ⟨hr,hbody⟩ := guard_bind_some.mp hc'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  cases hrow : logs[h]? with
  | none => simp [hrow] at hbody
  | some row =>
    rw [hrow] at hbody
    simp only [bind,Option.bind] at hbody
    cases hval : row[code-4]? with
    | none => simp [hval] at hbody
    | some val =>
      rw [hval] at hbody
      have hh := Option.some.inj hbody
      refine Or.inr (Or.inr ⟨hr.1.1,hr.1.2,hr.2,row,val,rfl,hval,?_⟩)
      exact ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm⟩

theorem endpoint_ceilDiv_cast_le (n : Nat) {d : Nat} (hd : 0 < d) :
    (n:ℝ)/Q/(d:ℝ) ≤ (ceilDiv n d:ℝ)/Q := by
  have hQ : (0:ℝ)<Q := by norm_num [Q]
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [div_div, mul_comm (Q:ℝ) (d:ℝ), ← div_div]
  apply (div_le_div_iff_of_pos_right hQ).mpr
  exact (div_le_iff₀ hd').mpr (by exact_mod_cast le_ceilDiv_mul (n:=n) hd)

end Favard.BalancedSchedule
