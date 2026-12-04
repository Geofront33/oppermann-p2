import OppermannP2.Analytic.D9CoarseGeometry
import OppermannP2.Analytic.D9DirectRun
import OppermannP2.Analytic.D9D6Run
import OppermannP2.Analytic.D9PrimeRun
import OppermannP2.Analytic.D9OrdinaryRun
import OppermannP2.Analytic.D9RunInteger

/-! A single interface for the five methods used on runs of modulus bits. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

def Method.shiftFits (method : Method) (last count : ℕ) : Prop :=
  match method with
  | .ordinary shift _ => shift≤last+1-count
  | _ => True

noncomputable def Method.runFactor (method : Method) (last count : ℕ) : ℝ :=
  let geometric : ℝ := (1-(177/250:ℝ)^count)/(1-177/250)
  match method with
  | .early => count
  | .ordinary shift _ => (lengthFactor (last+1-count) shift / lengthFactor last shift)*geometric
  | _ => geometric

theorem Method.run_sound {n A i last a count : ℕ} (method : Method)
    (valid : method.valid i last a) (fitted : method.shiftFits last count)
    (hn : 1999≤n) (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1)
    (P : Finset ℕ) (D : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (pBox : P⊆Ico (2^i) (2*2^i)) (dBox : ∀ k<count, D k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (prime : ∀ p∈P,p.Prime) (pWeight : ∀ p∈P, |w p|≤1) (dWeight : ∀ k<count, ∀ d∈D k, |c d|≤1)
    {rho tau : ℕ} (pCount : (P.card:ℝ)≤value rho*(2:ℝ)^i)
    (dCount : ∀ k<count, ((D k).card:ℝ)≤value tau*(2:ℝ)^(last-k)) :
    (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) ≤
      value (method.word tau rho)*method.runFactor last count := by
  have pNat : (P.card:ℝ)≤value rho*((2^i:ℕ):ℝ) := by push_cast; exact pCount
  have dNat (k : ℕ) (hk : k<count) : ((D k).card:ℝ)≤value tau*((2^(last-k):ℕ):ℝ) := by
    push_cast
    exact dCount k hk
  have room (k : ℕ) (hk : k<count) : k+(last-k)+i≤last+i := by omega
  cases method with
  | early =>
    have each (k : ℕ) (hk : k∈range count) := by
      have small : Method.early.valid i (last-k) a := by
        unfold Method.valid at valid ⊢
        omega
      exact Method.early.sound small hn hA height P (D k) w c pBox (dBox k (mem_range.mp hk))
        prime pWeight (dWeight k (mem_range.mp hk)) pCount (dCount k (mem_range.mp hk))
    calc
      _ ≤ ∑ _k∈range count, value 1 := sum_le_sum each
      _ = _ := by simp [Method.word,Method.runFactor,mul_comm]
  | direct first second =>
    rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
        ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
          apply sum_congr rfl
          intro k _
          rw [D9TerminalFirst.swap n A]]
    exact direct_run_sum (P:=last) (T:=i) hn height (fun k => last-k) (fun _ => i) room
      (fun _ => P) D w c (fun _ _ => pBox) dBox (fun _ _ => pWeight) dWeight (fun _ _ => pCount) dCount valid.1 valid.2
  | d6 onPrime powers =>
    cases onPrime with
    | false =>
      rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
          ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
            apply sum_congr rfl
            intro k _
            rw [D9TerminalFirst.swap n A]]
      exact d6_run_sum (P:=last) (T:=i) hn hA height (fun k => last-k) (fun _ => i)
        (fun k hk => ⟨Nat.sub_le _ _,le_rfl,room k hk⟩) (fun _ => P) D w c (fun _ _ => pBox) dBox
        (fun _ _ => pWeight) dWeight (fun _ _ => pNat) dNat valid
    | true =>
      exact d6_run_sum (P:=i) (T:=last) hn hA height (fun _ => i) (fun k => last-k)
        (fun k hk => ⟨le_rfl,Nat.sub_le _ _,by have := room k hk; omega⟩) D (fun _ => P) c w dBox (fun _ _ => pBox)
        dWeight (fun _ _ => pWeight) dNat (fun _ _ => pNat) valid
  | ordinary shift powers =>
    rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
        ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
          apply sum_congr rfl
          intro k _
          rw [D9TerminalFirst.swap n A]]
    simpa only [Method.word, Method.runFactor, mul_assoc] using
      ordinary_run_sum hn hA height fits fitted P D w c pBox dBox pWeight dWeight pNat dNat valid.2
  | prime shift powers lag =>
    obtain ⟨pLarge,sPos,sFits,sCap,endpoint,lagPower⟩ := valid
    exact prime_run_sum hn hA pLarge sPos sFits sCap height fits D P c w dBox pBox prime dWeight pWeight
      dNat pNat endpoint lagPower

#print axioms Method.run_sound

end OppermannP2.D9CoarseProfile
