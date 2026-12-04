import OppermannP2.HalfTerminalQuadraticExactReplay

/-! Read actual terminal fees from the verified exact-stage schedule. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints
open LegendreP2.Elementary (up)
open LegendreP2.Joint (linear)
open HalfJoint (localFee width)
open Greaves (score)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private lt_edge from LegendreP2.JointWindow

set_option maxRecDepth 35000
set_option maxHeartbeats 1800000

def feeAddress (lo k offset : ℕ) : ℕ := 33536-lo+(k+1)+offset

def wordOffer (t : TerminalWords) (lo hi k offset : ℕ) : ℤ :=
  let s := feeAddress lo k offset
  t.marks 0 s true + ((hi-lo+offset:ℕ):ℤ)*t.hard.pos s

def roundedOffer (t : TerminalWords) (lo hi k offset : ℕ) : ℕ :=
  up (wordOffer t lo hi k offset).toNat (hi-472)

theorem readCharge_of_offer {t : TerminalWords} {lo hi : ℕ} (order : lo≤hi)
    (fit : lo≤33536) (room : 472≤hi) (k offset : ℕ) :
    readCharge t (hi-472) k (feeAddress lo k offset) = wordOffer t lo hi k offset := by
  have move : ((hi-472:ℕ):ℤ)-k-channelResidual (feeAddress lo k offset) 0 = ((hi-lo+offset:ℕ):ℤ) := by
    unfold channelResidual feeAddress
    push_cast [Nat.cast_sub fit,Nat.cast_sub room,Nat.cast_sub order]
    ring
  unfold readCharge wordOffer
  rw [move,linear,ite_eq_left (Int.natCast_nonneg _)]

theorem readCharge_rounded {t : TerminalWords} {lo hi : ℕ} (order : lo≤hi)
    (fit : lo≤33536) (room : 472<hi) (k offset : ℕ) :
    readCharge t (hi-472) k (feeAddress lo k offset) ≤ ((hi-472:ℕ):ℤ)*roundedOffer t lo hi k offset := by
  rw [readCharge_of_offer order fit room.le]
  have positive : 0<hi-472 := by omega
  have rounded : (wordOffer t lo hi k offset).toNat ≤ (hi-472)*roundedOffer t lo hi k offset :=
    (ceilDiv_le_iff_le_mul positive).mp (le_refl _)
  have real : ((wordOffer t lo hi k offset).toNat:ℤ) ≤ ((hi-472:ℕ):ℤ)*roundedOffer t lo hi k offset :=
    by exact_mod_cast rounded
  exact (by omega : _ ≤ ((wordOffer t lo hi k offset).toNat:ℤ)).trans real

namespace ExactReplay

/-- Every exact-stage prefix can be used at any eligible, readable offset. -/
theorem fee_of_scan {n A lo hi count p offset : ℕ} (row : InFiniteScore lo hi n)
    (side : A=n^2 ∨ A=n*(n+1)) (high : hi≤physicalHigh) (large : 2^60≤n)
    (fit : lo≤33536) (order : lo≤hi) (room : 472<hi) (stops : 1600+count≤2816)
    (prime : p.Prime) (roughPrime : 5793≤p) (last : (p:ℝ)<edge ((hi-472:ℕ):ℝ))
    (level : (scan count).level ≤ smallScore p)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (space : 2*(scan count).level+(hi-472) ≤ 2*hi)
    (rough : ((2*hi:ℕ):ℝ)-2*(hi-472:ℕ) ≤ score 5793) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤
      roundedOffer (scan count).words lo hi (smallScore p) offset := by
  let state := scan count
  have checked := scan_sound row side high large fit stops
  have p_after : edge state.level≤(p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge level))
  have members (q : ℕ) (member : q∈seen (1600+count)) :
      q.Prime ∧ q<p ∧ score q<state.level ∧
        score q-(((2*hi:ℕ):ℝ)-2*(hi-472:ℕ)) ≤ weight q := by
    obtain ⟨below,notBase⟩ := mem_sdiff.mp member
    have above : 5793≤q := by
      unfold base at notBase
      exact le_of_not_gt (fun h => notBase (Nat.mem_primesBelow.mpr ⟨h,(Nat.mem_primesBelow.mp below).2⟩))
    have inBucket : q∈MarkBuckets.bucket 1600 (1600+count) := by
      rw [←physical_bucket]
      exact mem_filter.mpr ⟨below,above⟩
    obtain ⟨pr,loScore,_⟩ := score_members.mp inBucket
    have wOrder : smallScore q+1-944 ≤ state.level-944 := by
      have h := (checked.2.1 q member).2
      change ((smallScore q+1-944:ℕ):ℝ) ≤ ((state.level-944:ℕ):ℝ) at h
      exact_mod_cast h
    have lower : smallScore q+1 ≤ state.level := by omega
    have q_before : (q:ℝ)<edge state.level :=
      (BuchstabTwoCut.score_lt_edge pr).mp (lt_of_lt_of_le (Nat.lt_succ_self _) lower)
    have qScore := (lt_edge pr ((smallScore q+1:ℕ):ℝ)).mpr
      ((BuchstabTwoCut.score_lt_edge pr).mp (Nat.lt_succ_self _))
    refine ⟨pr,by exact_mod_cast q_before.trans_le p_after,(lt_edge pr _).mpr q_before,?_⟩
    have diff : ((2*hi:ℕ):ℝ)-2*(hi-472:ℕ)=944 := by
      rw [Nat.cast_sub (by omega : 472≤hi)]
      push_cast
      ring
    unfold weight
    rw [diff,Nat.cast_sub (by omega : 944 ≤ smallScore q+1)]
    norm_num only [Nat.cast_ofNat]
    linarith only [qScore]
  apply fee_of_terminal_words (B:=seen (1600+count)) (w:=weight)
    (z:=5793) (Y:=hi-472) (J:=2*hi) (Q:=Grid.Q)
    (by decide) (by omega) prime roughPrime last level (by unfold feeAddress; omega)
    readable space rough members checked.2.2
  exact readCharge_rounded order fit room (smallScore p) offset

#print axioms fee_of_scan

end ExactReplay
end OppermannP2.HalfTerminalQuadratic
