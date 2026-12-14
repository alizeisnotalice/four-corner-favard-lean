import Favard.BalancedEndpointLate
import Favard.BalancedEndpointPositive
import Favard.BalancedEndpointCapData
import Favard.BalancedEndpointLineProof
import Favard.BalancedHistoryUpperCut

/-! The checked line codes control the opposing runs on a retained slope. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard.BalancedSchedule

private theorem archiveLine_before_cap {z : Zone} {l : Layer} {i : Fin 4} {side : Bool} {a v : ℕ}
    (hline : endpointLineCoefficients momentLogs z l.left i.val (endpointCode l i side) = some (a,v)) (hleft : l.left ≤ 1000000)
    {n : ℕ} {w t A : ℝ} (hw : 0 ≤ w) (hA : 1 ≤ A)
    (hdet : ∀ P : List ℤ, shortPrefix 192 P → ∀ (j : Fin 4) (k : ℕ), historyR P (endpointOpp j) k t ≤
      A*Real.exp (endpointNu z j*k))
    (hpos : EndpointPositiveGood n l.left w t) (P : List ℤ) (hP : shortPrefix 192 P)
    (hm : 0 < P.length) (hj : prefixIndex n w ≤ P.length) (k : ℕ) (hk : P.length+k ≤ n) :
    historyR P (endpointOpp i) k t ≤ A*Real.exp (((a:ℝ)/Q)*w+((v:ℝ)/Q)*k) := by
  let s := (l.left:ℝ)/1000000
  rcases endpoint_lineCoefficients_cases hline with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨hlo,hhi,hidx,row,N,hrow,hN,rfl,rfl⟩
  · simpa only [endpointNu,Nat.cast_zero,zero_div,zero_mul,zero_add] using hdet P hP i k
  · have he : ((1000000-l.left)*millionth:ℕ)/((Q:ℝ)) = 1-s := by
      push_cast [Nat.cast_sub hleft]
      dsimp [s]
      norm_num [millionth,Q]
      ring
    rw [he,Nat.cast_zero,zero_div,zero_mul,add_zero]
    have hh := hpos P hP hm hj k hk (Sum.inl i)
    change historyR P (endpointOpp i) k t ≤ Real.exp ((1-s)*w/(1:ℝ)+Real.log 1/1*k) at hh
    simp only [Real.log_one,div_one,zero_mul,add_zero] at hh
    exact hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le hA)
  · let r := endpointCode l i side
    let u : Fin 3 := ⟨i.val,hidx⟩
    let j : Fin 9 := ⟨r-4,by change r ≤ 12 at hhi; omega⟩
    have hr : 0 < r := by change 4 ≤ r at hlo; omega
    have hjr : j.val+4 = r := Nat.sub_add_cancel hlo
    have he : ((1000000-l.left)*millionth:ℕ)/((Q:ℝ)) = 1-s := by
      push_cast [Nat.cast_sub hleft]
      dsimp [s]
      norm_num [millionth,Q]
      ring
    have hNr : (momentLogs[i.val]!)[j.val]! = N := by
      have hrO : momentLogs[i.val]! = row := endpointGetBang_eq hrow
      change (momentLogs[i.val]!)[r-4]! = N
      rw [hrO]
      exact endpointGetBang_eq hN
    have ha := endpoint_ceilDiv_cast_le ((1000000-l.left)*millionth) hr
    rw [he] at ha
    have hlog := moment_log_bounds u j
    change Real.log (endpointMomentRate u j) ≤ ((momentLogs[i.val]!)[j.val]! : ℝ)/Q at hlog
    rw [hNr] at hlog
    have hv := (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) r)).trans (endpoint_ceilDiv_cast_le N hr)
    have hh := hpos P hP hm hj k hk (Sum.inr (u,j))
    change historyR P (endpointOpp i) k t ≤
      Real.exp ((1-s)*w/((j.val+4:ℕ):ℝ)+(Real.log (endpointMomentRate u j)/((j.val+4:ℕ):ℝ))*k) at hh
    rw [hjr] at hh
    have hle : (1-s)*w/(r:ℝ) ≤ ((ceilDiv ((1000000-l.left)*millionth) r:ℕ):ℝ)/Q*w := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ha hw
    exact hh.trans ((Real.exp_le_exp.mpr (add_le_add hle
      (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)))).trans (le_mul_of_one_le_left (Real.exp_pos _).le hA))

/-- All selected opposing lines on one archive layer have uniform cap prefactors. -/
theorem endpointCap_of_selected {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (hz : z=zone1 ∨ z=zone2) (hcaps : computeLayerCaps opponents momentLogs z l = some caps)
    (i : Fin 4) (side : Bool) {A : ℝ} (hA : 1 ≤ A) :
    ∃ M ≥ 0, ∀ (n : ℕ) (w t : ℝ), 0 ≤ w →
      (∀ P : List ℤ, shortPrefix 192 P → ∀ (j : Fin 4) (k : ℕ), historyR P (endpointOpp j) k t ≤
        A*Real.exp (endpointNu z j*k)) → EndpointPositiveGood n l.left w t → EndpointLateGood z n w t →
      ∀ (P : List ℤ) (k : ℕ), shortPrefix 192 P → 0 < P.length → prefixIndex n w ≤ P.length →
      (1033/1000:ℝ)*w ≤ P.length → P.length+k ≤ n → (k ≤ P.length ∨ side = true) →
      historyR P (endpointOpp i) k t ≤ M*Real.exp (((endpointCap caps i side:ℕ):ℝ)/Q*w) := by
  obtain ⟨law,a,v,q,hlaw,hline,hnu,hd,hleft,_,hshort,hlong,hcap⟩ := endpoint_lineCap_covers (archiveCap_get hcaps i side)
  have hl : law = opponents[i.val]! := (endpointGetBang_eq hlaw).symm
  subst law
  let δ := endpointOppDecay i
  let ν := endpointNu z i
  let va := (v:ℝ)/Q
  let aa := (a:ℝ)/Q
  let q₀ := (q:ℝ)/Q
  let M := A*Real.exp va+1/(1-Real.exp (-(δ-ν)/2))
  have hν : 0 ≤ ν := (opponent_positive_decay hz i).1.le
  have hd' : ν < δ := by
    simpa only [ν,δ,dLower,Rat.cast_div,Rat.cast_natCast] using (opponent_positive_decay hz i).2.1
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le)
    (div_nonneg zero_le_one (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hd']))))
  refine ⟨M,hM,?_⟩
  intro n w t hw hdet hpos hlate P k hP hm hj hβ hn hmode
  have hinc (j : ℕ) (hj' : j < k) : |historyR P (endpointOpp i) (j+1) t-historyR P (endpointOpp i) j t| ≤
      1*Real.exp (if j ≤ P.length then w/2-δ*j else (w-(δ+ν)*P.length-(δ-ν)*j)/2) := by
    have h := hlate.2 i P j hP (by omega)
    change _ ≤ Real.exp (w/2+historyIncrementExponent δ ν P.length j) at h
    have he : w/2+historyIncrementExponent δ ν P.length j =
        if j ≤ P.length then w/2-δ*j else (w-(δ+ν)*P.length-(δ-ν)*j)/2 := by
      unfold historyIncrementExponent
      split_ifs <;> ring
    rw [historyIncrement,he] at h
    simpa only [one_mul] using h
  exact balancedUpperCut (v:=va) (cut:=q₀) (a:=aa) (d:=δ) (nu:=ν)
    (zero_le_one.trans hA) zero_le_one hw (div_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg Q))
    (div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg Q))
    hν hd' hβ hmode hcap (hshort.trans hcap) (fun h => (hlong h).trans hcap)
    (fun j hj' => archiveLine_before_cap hline hleft hw hA hdet hpos P hP hm hj j (by omega)) hinc

end Favard.BalancedSchedule
