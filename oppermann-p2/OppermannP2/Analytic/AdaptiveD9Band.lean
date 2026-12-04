import OppermannP2.D9Margin
import OppermannP2.Analytic.AdaptiveD9CompactPairBank

/-! Shared inputs for a band of quarter-heights. The initial weight can use
the local upper height, while each row reads from a shared checked table. -/

namespace OppermannP2.AdaptiveD9Band

open Finset LegendreP2
open HalfTable (Bounds Table scale halfTableVolume quarterPrefix)
open SievePointwise (score refund dyadicSquareDebit halfSupport)
open DyadicPrimeMass (Theta4 boundary)
open FineD9 (markedBitLo markedBitHi markedBitWords initialWord)

theorem quarter {x a count : ℕ} (lo : 2^a ≤ x) (hi : x < 2^(a+count)) :
    ∃ k : Fin count, 2^(a+k.val) ≤ x ∧ x < 2^(a+k.val+1) := by
  induction count with
  | zero => exact False.elim ((not_lt_of_ge lo) (by simpa only [Nat.add_zero] using hi))
  | succ count ih =>
    by_cases earlier : x < 2^(a+count)
    · obtain ⟨k, left, right⟩ := ih earlier
      exact ⟨k.castSucc, left, right⟩
    · exact ⟨Fin.last count, Nat.le_of_not_lt earlier, by simpa only [Fin.val_last,Nat.add_assoc] using hi⟩

theorem holdsAt (theta : Theta4) {n a count z : ℕ} (hn : 1999 ≤ n) (hz : 160 ≤ z)
    (lo : 2^a ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^(a+count))
    (Y K offset base credit : Fin count → ℕ) (table : Fin count → Table)
    (analytic : Fin count → ℕ → ℕ)
    (parameters : ∀ k, z < Y k ∧ 2*Y k ≤ a+k.val+1 ∧ a+k.val+1 < 3*Y k ∧
      a+k.val+1 ≤ z+2*Y k ∧ offset k ≤ base k ∧ base k < K k ∧ offset k+4*Y k < K k)
    (tables : ∀ k, 2^(a+k.val) ≤ (n^2+2*n)^4 →
      ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), Bounds (offset k) n A (K k) (quarterPrefix z) (table k))
    (marks : ∀ k, 2^(a+k.val) ≤ (n^2+2*n)^4 → ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ),
      ∀ i ∈ Icc (z/4) ((Y k-1)/4),
      (scale:ℝ)*∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi (Y k) i),
        max 0 ((Y k:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary z) ≤
        (analytic k i:ℝ)*Y k*halfTableVolume n z)
    (pairs : ∀ k, 2^(a+k.val) ≤ (n^2+2*n)^4 → ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ),
      (credit k:ℝ)*Y k*halfTableVolume n z ≤ (scale:ℝ)*
        ∑ m ∈ halfSupport n A (boundary z), halfTent n A m*refund (a+k.val+1:ℕ) (Y k) m)
    (margin : ∀ k, (0:ℤ) <
      ((scale-table k false (base k):ℕ)*initialWord (a+k.val+1) (Y k)/scale:ℕ) -
      (∑ i ∈ Icc (z/4) ((Y k-1)/4), min (analytic k i) (markedBitWords (table k) (offset k) z (Y k) i):ℕ) -
      dyadicSquareDebit (a+k.val) z scale + credit k) : OppermannP2.HoldsAt n := by
  obtain ⟨k, left, right⟩ := quarter lo hi
  obtain ⟨zy, low, high, compatible, start, live, markLive⟩ := parameters k
  exact FineD9.holdsAt_of_margin theta hn hz zy left right low high compatible start live markLive
    (analytic k) (tables k left) (marks k left) (pairs k left) (margin k)

#print axioms quarter
#print axioms holdsAt

end OppermannP2.AdaptiveD9Band

namespace OppermannP2.AdaptiveD9CompactPairBanks

open AdaptivePairRepriced (Choice profile)
open AdaptivePairError (cut)
open HalfTable (scale)
open LegendreP2

theorem Checked.reprice {bank : Banks} {a Z J₀ Y₀ J Y : ℕ} {c : Choice}
    (shared : Checked bank a Z J₀ Y₀ c) (gap : Y+cut c.p+cut c.q ≤ J) : Checked bank a Z J Y c := by
  obtain ⟨pmin, pmax, pq, zfit, _, readouts⟩ := shared
  exact ⟨pmin, pmax, pq, zfit, gap, readouts⟩

def ProfileChecked (bank : Banks) (Z : ℕ) (c : Choice) : Prop :=
  48 ≤ c.p ∧ c.p ≤ 66 ∧ c.p < c.q ∧ Z ≤ cut c.p ∧
    48 ≤ c.level/4 ∧ c.level < 625 ∧ c.level%8 = 0 ∧ c.error ≤ scale ∧
    c.error = HalfTable.Packed.read (errorRow bank c.penalty16 c.p) false c.level ⌈/⌉ 32 ∧
    ∀ k : Fin 15, supportWord bank c k (profile c (k.val+1)).1 = some (profile c (k.val+1)).2

instance (bank : Banks) (Z : ℕ) (c : Choice) : Decidable (ProfileChecked bank Z c) := by
  unfold ProfileChecked
  infer_instance

def repriced (Z a : ℕ) (c : Choice) : Option Choice :=
  (AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level (fun k => (profile c k).2)).map
    (fun spatial => { c with spatial })

theorem ProfileChecked.reprice {bank : Banks} {a Z J Y : ℕ} {c d : Choice}
    (shared : ProfileChecked bank Z c) (gap : Y+cut c.p+cut c.q ≤ J)
    (obtained : repriced Z a c = some d) : Checked bank a Z J Y d := by
  unfold repriced at obtained
  cases calculated : AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level (fun k => (profile c k).2) with
  | none => simp [calculated] at obtained
  | some spatial =>
    have equal : { c with spatial } = d := by simpa only [calculated, Option.map_some, Option.some.injEq] using obtained
    subst d
    obtain ⟨pmin, pmax, pq, zfit, lo, hi, multiple, efit, error, support⟩ := shared
    exact ⟨pmin, pmax, pq, zfit, gap, lo, hi, multiple, efit, error, calculated, support⟩

#print axioms Checked.reprice
#print axioms ProfileChecked.reprice

end OppermannP2.AdaptiveD9CompactPairBanks
