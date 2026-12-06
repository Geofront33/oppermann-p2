import OppermannP2.HalfTerminalSharedRead

/-! Read the marked-prime cost from a shared finite sieve state. The lower
score is the one certified for the integer half-window width. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (score)
open Cutpoints (edge)
open LegendreP2.Joint (linear)
open private lt_edge from LegendreP2.JointWindow

/-- A later marked address uses the hard-mass bound at the requested address. -/
def rawOfferAt (words : TerminalWords) (physical anchor span : ℕ) : ℤ :=
  words.marks 0 anchor true + ((span + (anchor-physical):ℕ):ℤ)*words.hard.pos physical

theorem quote_of_raw_at_address {bits trim n A lower hi level p fee anchor : ℕ}
    {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (order : lower ≤ hi) (fit : lower ≤ 33536) (trimFits : trim < hi) (trimCap : 2*trim ≤ 128*bits)
    (prime : p.Prime) (cut : 2^bits ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : level ≤ smallScore p) (pairRoom : 2*level+(hi-trim) ≤ 2*hi)
    (later : feeAddress lower (smallScore p) 0 ≤ anchor) (readable : anchor ≤ terminalHigh)
    (marks : ∀ q ∈ P, q.Prime ∧ score q < (level:ℝ) ∧ score q-(2*trim:ℕ) ≤ w q)
    (hard : TerminalCell lower ((2^bits:ℕ).primesBelow ∪ P) p (feeAddress lower (smallScore p) 0) →
      hardMass Grid.Q n A p ((2^bits:ℕ).primesBelow ∪ P) ≤ words.hard.pos (feeAddress lower (smallScore p) 0) ∧
      -hardMass Grid.Q n A p ((2^bits:ℕ).primesBelow ∪ P) ≤ words.hard.neg (feeAddress lower (smallScore p) 0))
    (marked : TerminalCell lower ((2^bits:ℕ).primesBelow ∪ P) p anchor → (0+1)*level ≤ anchor →
      signed Grid.Q n A p (jointWeight n A ((2^bits:ℕ).primesBelow) P w (Rebate.residual trim anchor 0)) true ≤
        words.marks 0 anchor true)
    (quote : rawOfferAt words (feeAddress lower (smallScore p) 0) anchor (hi-lower) ≤ ((hi-trim)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p (2^bits:ℕ) (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤ fee := by
  let k := smallScore p
  let Y := hi-trim
  let s := feeAddress lower k 0
  have ypos : 0 < Y := Nat.sub_pos_of_lt trimFits
  have live : k < Y := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have rebate : ((2*hi:ℕ):ℝ)-2*(Y:ℝ)=((2*trim:ℕ):ℝ) := by
    unfold Y
    push_cast [Nat.cast_sub trimFits.le]
    ring
  have rough : ((2*hi:ℕ):ℝ)-2*(Y:ℝ) ≤ score ((2^bits:ℕ):ℝ) := by
    rw [rebate,Nat.cast_pow,Nat.cast_ofNat,HalfGreaves.score_pow_two]
    exact_mod_cast trimCap
  have baseScore : edge k ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have scoreStart := (Joint.Packed.in_bucket_score (Joint.Packed.bucket_mem.mpr
    ⟨prime, baseScore, (BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have pEdge : edge level ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have members (q : ℕ) (member : q ∈ P) :
      q.Prime ∧ q < p ∧ score q < (level:ℝ) ∧ score q-(((2*hi:ℕ):ℝ)-2*Y) ≤ w q := by
    obtain ⟨isPrime, small, weight⟩ := marks q member
    have earlier : (q:ℝ) < edge level := (lt_edge isPrime _).mp small
    exact ⟨isPrime, by exact_mod_cast earlier.trans_le pEdge, small, by rwa [rebate]⟩
  have places : k+1 ≤ s-(33536-lower) := by unfold s feeAddress; omega
  have cell : TerminalCell lower ((2^bits:ℕ).primesBelow ∪ P) p s := by
    refine ⟨prime.pos, later.trans readable, by unfold s feeAddress; omega,
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) places), ?_⟩
    intro q inSets
    rcases mem_union.mp inSets with small | medium
    · obtain ⟨lt, qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (lt.trans_le cut))
    · exact (Nat.coprime_primes prime (members q medium).1).mpr (ne_of_gt (members q medium).2.1)
  have ⟨pos, neg⟩ := hard cell
  have cellAt : TerminalCell lower ((2^bits:ℕ).primesBelow ∪ P) p anchor :=
    ⟨cell.modulus_pos,readable,cell.starts.trans later,
      cell.score.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right later _)),cell.coprime⟩
  have markedRoom : (0+1)*level ≤ anchor :=
    (show (0+1)*level ≤ s by unfold s feeAddress; omega).trans later
  have atAnchor := marked cellAt markedRoom
  have atPhysical : ((Y:ℤ)-k-Rebate.residual trim s 0) = ((hi-lower:ℕ):ℤ) := by
    unfold Y s Rebate.residual feeAddress
    push_cast [Nat.cast_sub fit, Nat.cast_sub trimFits.le, Nat.cast_sub order]
    ring
  have difference : Rebate.residual trim s 0 - Rebate.residual trim anchor 0 = ((anchor-s:ℕ):ℤ) := by
    unfold Rebate.residual
    rw [Int.natCast_sub later]
    ring
  have translate : ((Y:ℤ)-k-Rebate.residual trim anchor 0) = ((hi-lower+(anchor-s):ℕ):ℤ) := by
    rw [Int.natCast_add, ← atPhysical, ← difference]
    ring
  have bound : signed Grid.Q n A p (jointWeight n A ((2^bits:ℕ).primesBelow) P w ((Y:ℝ)-k)) true ≤
      (rawOfferAt words s anchor (hi-lower):ℝ) := by
    have rounded := signed_at_translated_word (target:=(Y:ℤ)-k) w true atAnchor pos neg
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ite_eq_left rfl, translate,
      linear, ite_eq_left (Int.natCast_nonneg _)] at rounded
    exact rounded
  have rounded : (rawOfferAt words s anchor (hi-lower):ℝ) ≤ (Y:ℝ)*fee := by exact_mod_cast quote
  have enough : 2*(level:ℝ) ≤ ((2*hi:ℕ):ℝ)-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast pairRoom
  have feeBound := fee_of_half_state (Nat.two_pow_pos bits) rough scoreStart
    (by exact_mod_cast live.le) enough le_rfl members (bound.trans rounded)
  exact feeBound.trans_eq (mul_div_cancel_left₀ (fee:ℝ) (by exact_mod_cast ypos.ne'))

theorem quote_of_raw_at_bits {bits trim n A lower hi level p fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (order : lower ≤ hi) (fit : lower ≤ 33536) (trimFits : trim < hi) (trimCap : 2*trim ≤ 128*bits)
    (prime : p.Prime) (cut : 2^bits ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : level ≤ smallScore p) (pairRoom : 2*level+(hi-trim) ≤ 2*hi)
    (readable : feeAddress lower (smallScore p) 0 ≤ terminalHigh)
    (marks : ∀ q ∈ P, q.Prime ∧ score q < (level:ℝ) ∧ score q-(2*trim:ℕ) ≤ w q)
    (state : Sound trim Grid.Q n A lower level initial ((2^bits:ℕ).primesBelow) P w words)
    (quote : rawOffer words (feeAddress lower (smallScore p) 0) (hi-lower) ≤ ((hi-trim)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p (2^bits:ℕ) (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤ fee :=
  quote_of_raw_at_address order fit trimFits trimCap prime cut last before pairRoom le_rfl readable marks
    (fun cell => state.hard cell) (fun cell room => state.marked cell (by decide) room true)
    (by simpa [rawOfferAt,rawOffer] using quote)

theorem quote_of_raw {trim n A lower hi level p fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (order : lower ≤ hi) (fit : lower ≤ 33536) (trimFits : trim < hi) (trimCap : 2*trim ≤ 1664)
    (prime : p.Prime) (cut : 8192 ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : level ≤ smallScore p) (pairRoom : 2*level+(hi-trim) ≤ 2*hi)
    (readable : feeAddress lower (smallScore p) 0 ≤ terminalHigh)
    (marks : ∀ q ∈ P, q.Prime ∧ score q < (level:ℝ) ∧ score q-(2*trim:ℕ) ≤ w q)
    (state : Sound trim Grid.Q n A lower level initial ((8192:ℕ).primesBelow) P w words)
    (quote : rawOffer words (feeAddress lower (smallScore p) 0) (hi-lower) ≤ ((hi-trim)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 8192 (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤ fee :=
  quote_of_raw_at_bits (bits:=13) order fit trimFits trimCap prime cut last before pairRoom readable marks state quote

#print axioms quote_of_raw_at_address
#print axioms quote_of_raw

end OppermannP2.HalfTerminalQuadratic.Shared
