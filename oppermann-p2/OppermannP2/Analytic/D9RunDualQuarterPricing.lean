import OppermannP2.Analytic.D9RunDualPricing
import OppermannP2.Analytic.D9RunDualQuarterPrice

/-! Sum unit-quarter prices over an already checked modulus run. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837
open private d6_run_sum_price d7_cell_to_endpoint value_nonnegative le_of_value_le
  from OppermannP2.Analytic.D9RunDualPricing

open BrunLag BrunRectangle in
theorem Method.run_sound_dual_quarter {n A i last L a count : ℕ} (method : Method)
    (valid : method.valid i last (4*L)) (fitted : method.shiftFits last count)
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (later : 4*L ≤ a) (height : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (fits : count ≤ last+1) (positive : 0<count)
    (P : Finset ℕ) (D : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (pBox : P⊆Ico (2^i) (2*2^i)) (dBox : ∀ k<count, D k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (prime : ∀ p∈P,p.Prime) (pWeight : ∀ p∈P, |w p| ≤ 1) (dWeight : ∀ k<count, ∀ d∈D k, |c d| ≤ 1)
    {rho tau : ℕ} (pCount : (P.card:ℝ) ≤ value rho*(2:ℝ)^i)
    (dCount : ∀ k<count, ((D k).card:ℝ) ≤ value tau*(2:ℝ)^(last-k))
    {quote debit : ℕ} {roots : RootBounds} (word : method.wordCheck tau rho quote roots)
    (run : method.debitCheck last count quote debit) :
    method.runFastWord roots ≤ debit ∧
      (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) ≤ 
        quarterSlow L a*(value debit-value (method.runFastWord roots))+quarterFast L a*value (method.runFastWord roots) := by
  let loss := ∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)
  let slow := quarterSlow L a
  let fast := quarterFast L a
  let paid := method.runFactor last count
  have sn : 0 ≤ slow := (binaryPower_pos _).le
  have fn : fast ≤ slow := (height_component_factors (show (0:ℝ) ≤ ((a-4*L:ℕ):ℝ)/4 by positivity)).1
  have factorOne := method.one_le_runFactor positive fitted
  have factor : 0 ≤ paid := zero_le_one.trans factorOne
  have finish {mass share price : ℝ}
      (geometry : loss ≤ price*paid) (heightBound : price ≤ slow*(mass-share)+fast*share)
      (fastWord : value (method.runFastWord roots) ≤ share) (shareBound : share ≤ mass)
      (quoted : mass ≤ value quote) :
      method.runFastWord roots ≤ debit ∧ loss ≤ 
        slow*(value debit-value (method.runFastWord roots))+fast*value (method.runFastWord roots) := by
    have q := quote_dual_run sn fn factorOne (value_nonnegative _) fastWord shareBound quoted
      (Method.debitCheck_sound positive fitted run)
    exact ⟨le_of_value_le q.1, geometry.trans ((mul_le_mul_of_nonneg_right heightBound factor).trans q.2)⟩
  have free (zero : method.runFastWord roots=0)
      (raw : loss ≤ slow*(value (method.word tau rho)*paid)) :
      method.runFastWord roots ≤ debit ∧
        loss ≤ slow*(value debit-value (method.runFastWord roots))+fast*value (method.runFastWord roots) := by
    have common := raw.trans (mul_le_mul_of_nonneg_left (Method.run_quote_sound positive fitted word run) sn)
    refine ⟨by rw [zero]; exact Nat.zero_le _,?_⟩
    simpa only [zero,show value 0=0 by simp [value],sub_zero,mul_zero,add_zero] using common
  have pNat : (P.card:ℝ) ≤ value rho*((2^i:ℕ):ℝ) := by push_cast; exact pCount
  have dNat (k : ℕ) (hk : k<count) : ((D k).card:ℝ) ≤ value tau*((2^(last-k):ℕ):ℝ) := by
    push_cast
    exact dCount k hk
  have room (k : ℕ) (hk : k<count) : k+(last-k)+i ≤ last+i := by omega
  have swapped : loss=∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) := by
    apply sum_congr rfl
    intro k _
    rw [D9TerminalFirst.swap n A]
  have rhoPos := value_nonnegative rho
  have tauPos := value_nonnegative tau
  cases method with
  | early =>
    apply free rfl
    have each (k : ℕ) (hk : k∈range count) := by
      have small : 43+2*((last-k)+i)+2 ≤ L := by
        change 43+2*(last+i)+2 ≤ (4*L)/4 at valid
        omega
      exact early_modulus_cell_quarter (A:=A) hn later small height (D k) P c w (dBox k (mem_range.mp hk))
        pBox (dWeight k (mem_range.mp hk)) pWeight
    calc
      _ ≤ ∑ _k∈range count, heightDecay (4*L) a*value 1 := sum_le_sum each
      _ = _ := by
        dsimp [slow,paid]
        simp [Method.word,Method.runFactor,quarterSlow_eq later,mul_comm,mul_left_comm]
  | direct first second =>
    apply free rfl
    rw [swapped]
    dsimp [slow,paid]
    simpa only [quarterSlow_eq later,Method.word,Method.runFactor,mul_assoc] using
      direct_run_sum_height (P:=last) (T:=i) hn later height (fun k => last-k) (fun _ => i) room
      (fun _ => P) D w c (fun _ _ => pBox) dBox (fun _ _ => pWeight) dWeight (fun _ _ => pCount) dCount valid.1 valid.2
  | d6 onPrime powers =>
    cases onPrime with
    | false =>
      have geometry := d6_run_sum_price (P:=last) (T:=i) hn hA height (fun k => last-k) (fun _ => i)
        (fun k hk => ⟨Nat.sub_le _ _,le_rfl,room k hk⟩) (fun _ => P) D w c (fun _ _ => pBox) dBox
        (fun _ _ => pWeight) dWeight (fun _ _ => pNat) dNat
      rw [←swapped] at geometry
      exact finish geometry (d6Price_le_dual_quarter later valid word) (d6FastWord_le_share powers roots)
        (d6Share_le_mass powers roots) (d6Mass_le_word word)
    | true =>
      have geometry := d6_run_sum_price (P:=i) (T:=last) hn hA height (fun _ => i) (fun k => last-k)
        (fun k hk => ⟨le_rfl,Nat.sub_le _ _,by have := room k hk; omega⟩) D (fun _ => P) c w dBox (fun _ _ => pBox)
        dWeight (fun _ _ => pWeight) dNat (fun _ _ => pNat)
      exact finish geometry (d6Price_le_dual_quarter later valid word) (d6FastWord_le_share powers roots)
        (d6Share_le_mass powers roots) (d6Mass_le_word word)
  | ordinary shift powers =>
    let price := sqrt (value tau*value rho)*lengthFactor last shift*
      sqrt (diagonalPart last i shift a^2+positivePart last i shift a (4/15)^2+
        negativePart last i shift a (4/3)^2)
    let ratio := lengthFactor (last+1-count) shift/lengthFactor last shift
    have fee (k : ℕ) (hk : k<count) :
        |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ 
          (price*ratio)*(177/250:ℝ)^k+0 := by
      have jFits : shift ≤ last-k := by change shift ≤ last+1-count at fitted; omega
      have L : lengthFactor (last-k) shift ≤ lengthFactor (last+1-count) shift :=
        lengthFactor_le_run_start (by omega)
      rw [add_zero]
      exact d7_cell_to_endpoint hn hA jFits height P (D k) w c pBox (dBox k hk) pWeight (dWeight k hk)
        tauPos rhoPos (by norm_num) (by norm_num) pNat (dNat k hk)
        (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).1)
        (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).2)
        (Nat.sub_le _ _) le_rfl le_rfl (Nat.add_le_add_left (Nat.sub_le _ _) _)
        (room k hk) L
    have geometry := run_sum_le (by norm_num : (177/250:ℝ)≠1) fee
    rw [←swapped, mul_zero,add_zero,mul_assoc] at geometry
    exact finish geometry (d7Price_le_dual_quarter later ordinary_lag_words.1 ordinary_lag_words.2 valid.2 word)
      (d7FastWord_le_share powers roots) (d7Share_le_mass word) (d7Mass_le_word word)
  | prime shift powers lag =>
    obtain ⟨pLarge,sPos,sFits,sCap,endpoint,lagPower⟩ := valid
    let α : ℝ := originalPositive shift
    let β : ℝ := min (4/3) ((2:ℝ)^(-(shift:ℝ)/8)+1600/(207*(shift:ℝ)))
    let price := sqrt (value rho*value tau)*lengthFactor i shift*
      sqrt (diagonalPart i last shift a^2+positivePart i last shift a α^2+
        negativePart i last shift a β^2)
    have αPos : 0 ≤ α := by
      unfold α originalPositive
      push_cast
      exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
    have βPos : 0 ≤ β := le_min (by norm_num) (by positivity)
    have len : 0<lengthFactor i shift := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
    have fee (k : ℕ) (hk : k<count) :
        |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n) ≤ 
          price*(177/250:ℝ)^k+0 := by
      have quoted := d7_cell_to_endpoint hn hA sFits height (D k) P c w (dBox k hk) pBox
        (dWeight k hk) pWeight rhoPos tauPos αPos βPos (dNat k hk) pNat
        (fun _ hu => (prime_lag_budgets pLarge sPos sFits sCap pBox prime hu).1)
        (fun _ hu => (prime_lag_budgets pLarge sPos sFits sCap pBox prime hu).2)
        le_rfl (Nat.sub_le _ _) le_rfl le_rfl
        (by have := room k hk; omega : k+i+(last-k) ≤ i+last) (le_refl (lengthFactor i shift))
      rw [div_self len.ne',mul_one] at quoted
      exact quoted.trans_eq (by ring)
    have geometry := run_sum_le (by norm_num : (177/250:ℝ)≠1) fee
    rw [mul_zero,add_zero] at geometry
    exact finish geometry (d7Price_le_dual_quarter later (primePositiveWord_sound sPos)
      (primeNegativeWord_sound sPos lagPower) endpoint word) (d7FastWord_le_share powers roots)
      (d7Share_le_mass word) (d7Mass_le_word word)

#print axioms Method.run_sound_dual_quarter

end OppermannP2.D9CoarseProfile
