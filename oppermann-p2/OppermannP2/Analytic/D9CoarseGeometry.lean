import OppermannP2.Analytic.D9CoarseRectangle

/-! A checked rectangle may use the direct estimate or difference either axis. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunFourier
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

inductive Method where
  | early
  | direct (first second : ℕ)
  | d6 (onPrime : Bool) (powers : Powers)
  | ordinary (shift : ℕ) (powers : Powers)
  | prime (shift : ℕ) (powers : Powers) (lag : ℕ)

def Method.valid (m : Method) (i r a : ℕ) : Prop :=
  match m with
  | .early => 43+2*(r+i)+2 ≤ a/4
  | .direct first second =>
    PowerWord (8*((i:ℤ)+r)-a) 8 first ∧ PowerWord (4*(2*((i:ℤ)+r))-a) 4 second
  | .d6 false powers => ValidPowers r i r a powers
  | .d6 true powers => ValidPowers i r i a powers
  | .ordinary shift powers => shift ≤ r ∧ ValidPowers r i shift a powers
  | .prime shift powers lag =>
    2 ≤ i ∧ 1 ≤ shift ∧ shift ≤ i ∧ shift ≤ 4096 ∧
      ValidPowers i r shift a powers ∧ PowerWord (-(shift:ℤ)) 8 lag

instance (m : Method) (i r a : ℕ) : Decidable (m.valid i r a) := by
  cases m with
  | early => unfold Method.valid; infer_instance
  | direct => unfold Method.valid; infer_instance
  | d6 onPrime => cases onPrime <;> unfold Method.valid <;> infer_instance
  | ordinary => unfold Method.valid; infer_instance
  | prime => unfold Method.valid; infer_instance

def Method.word (m : Method) (modulusDensity primeDensity : ℕ) : ℕ :=
  match m with
  | .early => 1
  | .direct first second => directWord modulusDensity primeDensity first second
  | .d6 false powers => BrunD6Budget.word powers modulusDensity primeDensity
  | .d6 true powers => BrunD6Budget.word powers primeDensity modulusDensity
  | .ordinary _ powers => markedRectangleWord powers ordinaryPositiveWord ordinaryNegativeWord modulusDensity primeDensity
  | .prime shift powers lag => markedRectangleWord powers (primePositiveWord shift) (primeNegativeWord shift lag)
      primeDensity modulusDensity

theorem Method.sound {n A i r a : ℕ} (m : Method) (valid : m.valid i r a)
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modulusBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (primeWeight : ∀ p ∈ P, |w p| ≤ 1) (modulusWeight : ∀ d ∈ D, |c d| ≤ 1)
    {modulusDensity primeDensity : ℕ}
    (primeCount : (P.card:ℝ) ≤ value primeDensity*(2:ℝ)^i)
    (modulusCount : (D.card:ℝ) ≤ value modulusDensity*(2:ℝ)^r) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤ value (m.word modulusDensity primeDensity) := by
  have pn : 0 ≤ value primeDensity := by unfold value; positivity
  have dn : 0 ≤ value modulusDensity := by unfold value; positivity
  have pc : (P.card:ℝ) ≤ value primeDensity*((2^i:ℕ):ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using primeCount
  have dc : (D.card:ℝ) ≤ value modulusDensity*((2^r:ℕ):ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using modulusCount
  cases m with
  | early =>
    have height : 2^(4*(a/4))≤(n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide) (by omega : 4*(a/4)≤a)).trans score
    exact BrunLedger.early_modulus_cell hn valid height D P c w modulusBox primeBox modulusWeight primeWeight
  | direct first second =>
    rw [D9TerminalFirst.swap n A]
    exact direct_price hn score P D w c primeBox modulusBox primeWeight modulusWeight primeCount modulusCount valid.1 valid.2
  | d6 side powers =>
    cases side
    · rw [D9TerminalFirst.swap n A]
      exact BrunD6Budget.word_sound hn hA score P D w c primeBox modulusBox primeWeight modulusWeight pc dc valid
    · exact BrunD6Budget.word_sound hn hA score D P c w modulusBox primeBox modulusWeight primeWeight dc pc valid
  | ordinary shift powers =>
    rw [D9TerminalFirst.swap n A]
    exact halfTent_D7_marked_ordinary_word hn hA valid.1 score P D w c primeBox modulusBox
      primeWeight modulusWeight dn pn pc dc valid.2 le_rfl le_rfl
  | prime shift powers lag =>
    obtain ⟨il, sl, fits, cap, checked, power⟩ := valid
    exact halfTent_D7_marked_prime_word hn hA il sl fits cap score D P c w modulusBox primeBox
      prime modulusWeight primeWeight pn dn dc pc checked power le_rfl le_rfl

#print axioms Method.sound

end OppermannP2.D9CoarseProfile
