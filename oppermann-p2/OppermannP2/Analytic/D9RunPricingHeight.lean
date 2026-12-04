import OppermannP2.Analytic.D9RunPricing
import OppermannP2.Analytic.D9RunHeight
import OppermannP2.Analytic.D9DirectRunHeight

/-! Apply the common height factor before summing each certified run. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

theorem Method.run_sound_height {n A i last L H count : ℕ} (method : Method)
    (valid : method.valid i last (4*L)) (fitted : method.shiftFits last count)
    (hn : 1999≤n) (hA : A=n^2 ∨ A=n*(n+1)) (later : L≤H) (height : (2:ℕ)^(4*H)≤(n^2+2*n)^4) (fits : count≤last+1)
    (P : Finset ℕ) (D : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (pBox : P⊆Ico (2^i) (2*2^i)) (dBox : ∀ k<count, D k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (prime : ∀ p∈P,p.Prime) (pWeight : ∀ p∈P, |w p|≤1) (dWeight : ∀ k<count, ∀ d∈D k, |c d|≤1)
    {rho tau : ℕ} (pCount : (P.card:ℝ)≤value rho*(2:ℝ)^i)
    (dCount : ∀ k<count, ((D k).card:ℝ)≤value tau*(2:ℝ)^(last-k)) :
    (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) ≤
      heightDecay (4*L) (4*H)*(value (method.word tau rho)*method.runFactor last count) := by
  have order : 4*L≤4*H := Nat.mul_le_mul_left _ later
  have pNat : (P.card:ℝ)≤value rho*((2^i:ℕ):ℝ) := by push_cast; exact pCount
  have dNat (k : ℕ) (hk : k<count) : ((D k).card:ℝ)≤value tau*((2^(last-k):ℕ):ℝ) := by
    push_cast
    exact dCount k hk
  have room (k : ℕ) (hk : k<count) : k+(last-k)+i≤last+i := by omega
  cases method with
  | early =>
    have each (k : ℕ) (hk : k∈range count) := by
      have small : 43+2*((last-k)+i)+2≤L := by
        change 43+2*(last+i)+2≤(4*L)/4 at valid
        omega
      exact BrunLedger.early_modulus_cell_height (A:=A) hn later small height (D k) P c w (dBox k (mem_range.mp hk))
        pBox (dWeight k (mem_range.mp hk)) pWeight
    calc
      _ ≤ ∑ _k∈range count, heightDecay (4*L) (4*H)*value 1 := sum_le_sum each
      _ = _ := by simp [Method.word,Method.runFactor,mul_comm,mul_left_comm]
  | direct first second =>
    rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
        ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
          apply sum_congr rfl
          intro k _
          rw [D9TerminalFirst.swap n A]]
    simpa only [Method.word,Method.runFactor,mul_assoc] using
      direct_run_sum_height (P:=last) (T:=i) hn order height (fun k => last-k) (fun _ => i) room
      (fun _ => P) D w c (fun _ _ => pBox) dBox (fun _ _ => pWeight) dWeight (fun _ _ => pCount) dCount valid.1 valid.2
  | d6 onPrime powers =>
    cases onPrime with
    | false =>
      rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
          ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
            apply sum_congr rfl
            intro k _
            rw [D9TerminalFirst.swap n A]]
      simpa only [Method.word,Method.runFactor,mul_assoc] using
        d6_run_sum_height (P:=last) (T:=i) hn hA height order (fun k => last-k) (fun _ => i)
        (fun k hk => ⟨Nat.sub_le _ _,le_rfl,room k hk⟩) (fun _ => P) D w c (fun _ _ => pBox) dBox
        (fun _ _ => pWeight) dWeight (fun _ _ => pNat) dNat valid
    | true =>
      simpa only [Method.word,Method.runFactor,mul_assoc] using
        d6_run_sum_height (P:=i) (T:=last) hn hA height order (fun _ => i) (fun k => last-k)
        (fun k hk => ⟨le_rfl,Nat.sub_le _ _,by have := room k hk; omega⟩) D (fun _ => P) c w dBox (fun _ _ => pBox)
        dWeight (fun _ _ => pWeight) dNat (fun _ _ => pNat) valid
  | ordinary shift powers =>
    rw [show (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) =
        ∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) by
          apply sum_congr rfl
          intro k _
          rw [D9TerminalFirst.swap n A]]
    simpa only [Method.word, Method.runFactor, mul_assoc] using
      ordinary_run_sum_height hn hA height order fits fitted P D w c pBox dBox pWeight dWeight pNat dNat valid.2
  | prime shift powers lag =>
    obtain ⟨pLarge,sPos,sFits,sCap,endpoint,lagPower⟩ := valid
    simpa only [Method.word,Method.runFactor,mul_assoc] using
      prime_run_sum_height hn hA pLarge sPos sFits sCap height order fits D P c w dBox pBox prime dWeight pWeight
      dNat pNat endpoint lagPower

#print axioms Method.run_sound_height

end OppermannP2.D9CoarseProfile
