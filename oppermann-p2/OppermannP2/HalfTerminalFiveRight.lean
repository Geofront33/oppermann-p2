import OppermannP2.HalfTerminalQuadraticOffers
import OppermannP2.HalfTerminalQuadraticReadout

/-! Form the positive right column from the central and hard columns. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Joint.Direct25 (term)
open HalfTerminalQuadratic (marked_fallback_words signed_at_translated_word)

def rightUpper (a b baseWord hardP hardN center : ℤ) : ℤ :=
  let r := a+832
  min (b*baseWord+linear (r-b) hardP hardN) (center+linear 832 hardP hardN)

theorem right_upper_sound {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ)
    {a b baseWord hardP hardN center : ℤ} (cap_nonnegative : 0≤b)
    (weights : ∀ p∈P,0≤w p ∧ w p≤b)
    (baseMass : hardMass Q n A d base ≤ baseWord)
    (hardPositive : hardMass Q n A d (base∪P) ≤ hardP)
    (hardNegative : -hardMass Q n A d (base∪P) ≤ hardN)
    (central : signed Q n A d (jointWeight n A base P w a) true ≤ center) :
    signed Q n A d (jointWeight n A base P w ((a:ℝ)+832)) true ≤
      (rightUpper a b baseWord hardP hardN center:ℝ) := by
  have fallback := (marked_fallback_words w (a:=a+832) cap_nonnegative weights
    baseMass hardPositive hardNegative).1
  have shift := signed_at_translated_word w true (target:=a+832) central hardPositive hardNegative
  have moved : a+832-a=(832:ℤ) := by omega
  rw [moved] at shift
  push_cast at fallback shift
  simp only [ite_true] at shift
  unfold rightUpper
  rw [Int.cast_min]
  push_cast
  exact le_min fallback shift

/-- A child of a central or right address can use the right residual
and a signed translation of its zero-hit mass. -/
theorem child_word_sound {Q n A d v c i : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ)
    (up : Bool) {a right hardP hardN : ℤ} (live : 0 < i)
    (stored : signed Q n A d (jointWeight n A base P w ((a:ℝ)-i*v+832)) up ≤ right)
    (hardPositive : hardMass Q n A d (base∪P) ≤ hardP)
    (hardNegative : -hardMass Q n A d (base∪P) ≤ hardN) :
    signed Q n A d (jointWeight n A base P w ((a:ℝ)+832*c-i*((v:ℝ)-832))) up ≤
      (right+linear (if up then 832*((c+i-1:ℕ):ℤ) else -(832*((c+i-1:ℕ):ℤ))) hardP hardN:ℤ) := by
  let anchor : ℤ := a-(i:ℤ)*v+832
  let target : ℤ := a+832*c-(i:ℤ)*((v:ℤ)-832)
  have source : signed Q n A d (jointWeight n A base P w (anchor:ℝ)) up ≤ right := by
    simpa only [anchor,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using stored
  have step := signed_at_translated_word (target:=target) w up source hardPositive hardNegative
  have amount : target-anchor=832*((c+i-1:ℕ):ℤ) := by
    dsimp only [anchor,target]
    rw [Nat.cast_sub (by omega : 1 ≤ c+i),Nat.cast_add,Nat.cast_one]
    ring
  rw [amount] at step
  simpa only [target,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using step

def layerQuote (c : ℕ) (up : Bool) (atCenter : ℤ)
    (right : ℕ → Bool → ℤ) (hardP hardN : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i=0 then atCenter else
    right i (flip up i) +
      linear (if flip up i then 832*((c+i-1:ℕ):ℤ) else -(832*((c+i-1:ℕ):ℤ)))
        (hardP i) (hardN i)

/-- A Bonferroni offer for the next marked column, using the old right
column for every positive-degree term. -/
theorem truncated_offer_sound {Q n A d top c j : ℕ} {base P B : Finset ℕ} {g : Group}
    (w : ℕ → ℝ) (up : Bool) {a atCenter correction : ℤ}
    (right : ℕ → Bool → ℤ) (hardP hardN : ℕ → ℤ)
    (lower : 832 ≤ g.score) (weights : ∀ p∈P,0≤w p)
    (newWeights : ∀ p∈B,w p=(g.score:ℝ)-832)
    (cert : GroupCertificate Q top B g 1) (hQ : 0<Q)
    (dis : Disjoint P B) (cop : ∀ p∈B,d.Coprime p) (valid : legal up j B.card)
    (room : j*g.score≤top) (correction_nonnegative : 0≤correction)
    (center : signed Q n A d (jointWeight n A base P w ((a:ℝ)+832*c)) up ≤ atCenter)
    (old : ∀ i ≤ j, 0 < i → ∀ U∈B.powersetCard i,
      signed Q n A (d*divisor U) (jointWeight n A base P w ((a:ℝ)-i*g.score+832))
          (flip up i) ≤ right i (flip up i) ∧
      hardMass Q n A (d*divisor U) (base∪P) ≤ hardP i ∧
      -hardMass Q n A (d*divisor U) (base∪P) ≤ hardN i)
    (extra : j < B.card →
      0 < ((j+1:ℕ):ℤ)*((g.score:ℤ)-832)-(a+832*c) →
      ∃ z:ℤ, (j+1)*g.score≤top ∧
        (∀ U∈B.powersetCard (j+1), hardMass Q n A (d*divisor U) (base∪P) ≤ z) ∧
        (((j+1:ℕ):ℤ)*((g.score:ℤ)-832)-(a+832*c))*addterm Q g z (j+1) ≤ correction) :
    signed Q n A d (jointWeight n A base (P∪B) w ((a:ℝ)+832*c)) up ≤
      ((∑ i∈range (j+1),term Q g (layerQuote c up atCenter right hardP hardN) i)+correction:ℤ) := by
  have weightsB : ∀ p∈B,w p=((g.score:ℤ)-832:ℤ) := by
    intro p hp
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using newWeights p hp
  have cert' := HalfTerminalQuadratic.marked_truncation_word (Q:=Q) (n:=n) (A:=A) (d:=d)
    (base:=base) (P:=P) (B:=B) (g:=g) up j dis w weights
    (a+832*c) ((g.score:ℤ)-832) (by omega) weightsB cert hQ cop valid room
    (layerQuote c up atCenter right hardP hardN) correction correction_nonnegative ?_ extra
  · simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using cert'
  · intro i hi U hU
    rcases Nat.eq_zero_or_pos i with rfl|positive
    · have empty : U=∅ := by simpa only [powersetCard_zero,mem_singleton] using hU
      simpa [empty,divisor,layerQuote,LegendreP2.FiniteSieve.flip] using center
    · obtain ⟨mark,pos,neg⟩ := old i hi positive U hU
      have hit := child_word_sound (v:=g.score) (c:=c) (i:=i) w (flip up i) positive mark pos neg
      simpa only [layerQuote,ite_eq_right positive.ne',Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
        Int.cast_ofNat] using hit

#print axioms right_upper_sound
#print axioms child_word_sound
#print axioms truncated_offer_sound

end OppermannP2.HalfTerminalFive
