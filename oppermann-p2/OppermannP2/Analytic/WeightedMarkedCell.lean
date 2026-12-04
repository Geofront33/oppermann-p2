import OppermannP2.Analytic.WeightedMarkedBin
import OppermannP2.Analytic.WeightedMarkedD5

/-! A fixed integer certificate for the choice of one of the actual
D5–D7 bounds in a marked rectangle of the first D9 lane. -/

namespace OppermannP2.WeightedMarkedCell

open Finset Real WeightedMarkedBin WeightedMarkedRectangle BrunBudget
open AdaptiveSecondRectangle (modulusBin modulus_box)
open HalfTable (quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4)

inductive Method where
  | early
  | direct (lin quad : ℕ)
  | completeModulus (powers : Powers)
  | completePrime (powers : Powers)
  | truncateModulus (j : ℕ) (powers : Powers)
  | truncatePrime (j lag : ℕ) (powers : Powers)

def Method.word (i r rho : ℕ) : Method → ℕ
  | .early => 1
  | .direct lin quad => WeightedMarkedD5.word i rho lin quad
  | .completeModulus powers => WeightedD6Budget.word powers rho (primeWord i) (modulusWord r rho)
  | .completePrime powers => WeightedD6Budget.word powers (primeWord i) (modulusWord r rho) (primeWord i)
  | .truncateModulus _ powers => WeightedBrunBudget.word powers ordinaryPositiveWord ordinaryNegativeWord
      (modulusWord r rho) (primeWord i)
  | .truncatePrime j lag powers => WeightedBrunBudget.word powers (primePositiveWord j) (primeNegativeWord j lag)
      (primeWord i) (modulusWord r rho)

def Method.Valid (i r : ℕ) : Method → Prop
  | .early => 43+2*(r+i)+2 ≤ 489
  | .direct lin quad => PowerWord (WeightedMarkedD5.exponentNumerator 1956 i r) 8 lin ∧
      PowerWord (WeightedMarkedD5.exponentNumerator 1956 i r) 4 quad
  | .completeModulus powers => ValidPowers r i r 1956 powers
  | .completePrime powers => ValidPowers i r i 1956 powers
  | .truncateModulus j powers => j ≤ r ∧ ValidPowers r i j 1956 powers
  | .truncatePrime j lag powers => 1 ≤ j ∧ j ≤ i ∧ ValidPowers i r j 1956 powers ∧ PowerWord (-(j:ℤ)) 8 lag

instance (i r : ℕ) (m : Method) : Decidable (m.Valid i r) := by
  cases m <;> unfold Method.Valid <;> infer_instance

/-- For any of the stored methods, use the same actual translated half,
bracket support, marked primes, and ordinary input norm. -/
theorem sound (theta : Theta4) {n A i j r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    (hi : i ∈ Icc 47 238)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (count : ((modulusBin rows j r).card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    (m : Method) (checked : m.Valid i r) :
    |halfTentRectangle n A (modulusBin rows j r) (marks i)
      AdaptiveWindow.sign (markerWeight i)| / sqrt ((n:ℝ)^2+2*n) ≤ value (m.word i r rho) := by
  let P := marks i
  let D := modulusBin rows j r
  let w := markerWeight i
  let c := AdaptiveWindow.sign
  have lower := (mem_Icc.mp hi).1
  have pb := mark_box hi
  have db := modulus_box brackets (j:=j) (r:=r)
  have pr : ∀ p ∈ P, p.Prime := fun _ hp => mark_prime hi hp
  have sq : ∀ d ∈ D, Squarefree d := fun _ hd => modulus_squarefree brackets hd
  have wu : ∀ p ∈ P, |w p| ≤ 1 := fun _ hp => markerWeight_abs_le hi hp
  have cu : ∀ d ∈ D, |c d| ≤ 1 := fun d _ => (AdaptiveWindow.abs_sign d).le
  cases m with
  | early =>
    have valid : 43+2*(r+i)+2 ≤ 489 := checked
    have height' : (2:ℕ)^(4*489) ≤ (n^2+2*n)^4 := height
    exact BrunLedger.early_modulus_cell hn valid height' D P c w db pb cu wu
  | direct lin quad =>
    exact WeightedMarkedD5.word_sound theta hn height lower P D w c pb db pr wu cu count checked.1 checked.2
  | completeModulus powers =>
    exact d6_modulus theta hn hA height lower P D w c pb db pr sq wu cu count checked
  | completePrime powers =>
    exact d6_prime theta hn hA height lower P D w c pb db pr sq wu cu count checked
  | truncateModulus length powers =>
    exact d7_modulus theta hn hA height lower checked.1 P D w c pb db pr sq wu cu count checked.2
  | truncatePrime length lag powers =>
    have cap : length ≤ 4096 := checked.2.1.trans ((mem_Icc.mp hi).2.trans (by decide))
    exact d7_prime theta hn hA height lower checked.1 checked.2.1 cap
      P D w c pb db pr sq wu cu count checked.2.2.1 checked.2.2.2


/-- Combine all selected methods in one binary marked prime block, then
add the upward-rounded harmonic word. -/
def blockWord (i q relative : ℕ) (density : ℕ → ℕ) (method : ℕ → Method) : ℕ :=
  AdaptiveMarkedHarmonic.harmonicWord (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i) relative +
    AdaptiveMarkedSpatial.spatialWord (capWord i) q (fun r => (method r).word i r (density r))

/-- The final analytic marked-column bound, from the verified method data,
rounded directed harmonic error, and ordinary or deficit support words. -/
theorem block_sound (theta : Theta4) {n A i j q relative : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    (hi : i ∈ Icc 47 238) (level : j ≤ 4*q) (qsize : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relativeBound :
      AdaptiveSupport.harmonic (rows true j) - LegendreP2.BlockSieve.V (quarterPrefix 190) ≤
        LegendreP2.BlockSieve.V (quarterPrefix 190) * AdaptiveWords.profileValue relative)
    (density : ℕ → ℕ) (method : ℕ → Method)
    (counts : ∀ r < q, ((modulusBin rows j r).card:ℝ) ≤ value (density r)*((2^r:ℕ):ℝ))
    (checked : ∀ r < q, (method r).Valid i r) :
    AdaptiveFirstLedger.MarkBlockBound n A (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 955 i)
      (blockWord i q relative density method) := by
  have space := spatial theta hn hi level qsize brackets
    (fun r => (method r).word i r (density r))
    (fun r hr => sound theta hn hA height hi brackets (counts r hr) (method r) (checked r hr))
  have interval := mem_Icc.mp hi
  exact AdaptiveMarkedHarmonic.cofactor_word theta n A
    (by unfold FineD9.markedBitLo FineD9.markedBitHi; omega)
    (by unfold FineD9.markedBitLo FineD9.markedBitHi; omega)
    (by unfold FineD9.markedBitLo; omega)
    (by unfold FineD9.markedBitHi; omega) brackets relativeBound space

/-- The selected D7 modulus-axis cell for marker i=133 and support bit
r=121, as independently read from the archive with its full-deficit word. -/
theorem sample133 :
    let m := Method.truncateModulus 46 ⟨759250126,348117718,1117,1⟩
    m.Valid 133 121 ∧ m.word 133 121 64565504 = 568224 := by
  decide +kernel

end OppermannP2.WeightedMarkedCell
