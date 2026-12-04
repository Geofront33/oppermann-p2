import OppermannP2.HalfTerminalQuadraticHard
import OppermannP2.HalfTerminalQuadraticPilotSound

/-! Transfer the fully checked hard prefix to the first physical marked block. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open Finset LegendreP2 LegendreP2.FiniteSieve
open Greaves.First (prior)
open FiniteSieve.Packed (Pair)
open Pilot (firstMarked firstMarkedPrimes firstMarked_cert)

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 32000

theorem all_hard {n A lower upper : ℕ} {start output : Pair}
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (row : InFiniteScore lower upper n)
    (loaded : Simd.Agrees Simd.words terminalHigh terminalWheel start)
    (checked : scan 448 1152 start = some output) :
    Sound n A lower ((5793:ℕ).primesBelow) output := by
  rw [←cutoff_eq]
  exact scan_sound (by decide) (seed_sound (A:=A) large fit row loaded) checked

theorem first_marked_sound {n A lower : ℕ} {baseWords : Pair} {w : ℕ → ℝ}
    (hard : Sound n A lower ((5793:ℕ).primesBelow) baseWords)
    (weight : ∀ p∈firstMarkedPrimes, w p = (657:ℝ)) :
    let base := Simd.wordTable Simd.words baseWords
    ((TerminalWords.seed base).advance base true Grid.Q 0 0 4 firstMarked).Sound
      Grid.Q n A lower 1601 false ((5793:ℕ).primesBelow) firstMarkedPrimes w := by
  let base := Simd.wordTable Simd.words baseWords
  let P := (5793:ℕ).primesBelow
  have baseBound {d s : ℕ} (cell : TerminalCell lower P d s) :
      HalfJoint.hardMass Grid.Q n A d P ≤ base.pos s ∧
      -HalfJoint.hardMass Grid.Q n A d P ≤ base.neg s := by
    simpa only [base,Simd.wordTable,Simd.words,Int.cast_neg] using hard cell
  have first : (TerminalWords.seed base).Sound Grid.Q n A lower 0 true P ∅ w :=
    TerminalWords.seed_sound w base (fun c => baseBound c)
  have disjoint : Disjoint (P ∪ ∅) firstMarkedPrimes := by
    rw [union_empty]
    apply disjoint_left.mpr
    intro p hp hq
    have before := (Nat.mem_primesBelow.mp hp).1
    simp only [firstMarkedPrimes,mem_insert,mem_singleton] at hq
    omega
  have primes : ∀ p∈P∪∅, p.Prime := by
    rw [union_empty]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have count (x : ℕ) : (LegendreP2.Joint.hits firstMarkedPrimes x).card ≤ 4 :=
    (card_le_card (filter_subset _ _)).trans (by decide +kernel)
  have next := TerminalWords.advance_sound first firstMarked_cert (by decide) (M:=4) (by decide)
    disjoint primes (by decide) (Or.inl rfl) (by decide) (by intro _; decide +kernel)
    (previousWeight:=0) (by simp) (by decide)
    (fun p hp => by simpa only [show firstMarked.score-944=657 from rfl, Nat.cast_ofNat] using weight p hp)
    (fun x _ => count x) base (fun c => (baseBound c).1)
  simpa only [empty_union,show firstMarked.score=1601 from rfl,P,base] using next

theorem score_cap_before_d9 {n : ℕ}
    (before : n < 19989592653189484281628711314204010817262556755674618423296350976747254585) :
    (n+1)^128 ≤ 2^31168 := by
  have bound : n+1 ≤ 19989592653189484281628711314204010817262556755674618423296350976747254585 :=
    Nat.succ_le_of_lt before
  exact (Nat.pow_le_pow_left bound 128).trans (by decide +kernel)

#print axioms all_hard
#print axioms first_marked_sound
#print axioms score_cap_before_d9

end OppermannP2.HalfTerminalQuadratic.HardReplay
