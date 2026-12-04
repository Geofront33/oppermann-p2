import OppermannP2.HalfTerminalQuadraticStock64ChordMasks
import OppermannP2.HalfTerminalQuadraticStock64HeadChords

/-! Use the shared chord bound to price the marking in an entire score row. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2.FiniteSieve.SimdWords
open OrdinaryPackedRuns (PackedState)

set_option Elab.async false

def ChordWindow.checkChordPair (w : ChordWindow) (words : ℕ × ℕ) (c : HeadChord) : Bool :=
  decide (c.first=w.first ∧ c.last+1=w.first+w.count) &&
    w.checkPair words c.hard c.mark c.hardStep c.markStep

def ChordWindow.checkChord (w : ChordWindow) (words : PackedState) (c : HeadChord) : Bool :=
  w.checkChordPair (words.hardWords.a, words.marks 0 true) c

theorem ChordWindow.chord_bound {w : ChordWindow} {words : PackedState}
    {c : HeadChord} {q span : ℕ} (left : w.first≤q) (right : q<w.first+w.count)
    (selected : digit w.mask (q-w.first)=radix-1) (checked : w.checkChord words c=true) :
    (c.denominator:ℤ)*rawOffer words.read q span ≤ c.rawNumer q span := by
  obtain ⟨geom, verified⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨beginning, ending⟩ := of_decide_eq_true geom
  have length : w.count-1=c.last-c.first := by omega
  have shifted := ChordWindow.raw_bound (i:=q-w.first) (span:=span)
    (by omega : q-w.first<w.count) selected verified
  rw [Nat.add_sub_of_le left, ChordWindow.scale, length] at shifted
  apply shifted.trans
  unfold HeadChord.rawNumer HeadChord.hardNumer HeadChord.markNumer
  rw [beginning, Nat.cast_sub left]
  apply le_of_eq
  ring

theorem middle_offer_of_chord {words : PackedState} (i : Fin 99) {k : ℕ}
    (first : 5633≤k) (last : k<8705)
    (checked : let j := middleStage k
      let q := 33537-(rowAt i).lo+k
      let p := addressPanel (q-firstScore j)
      (middleWindow j p).checkChord words (headChord j p)=true) :
    let r := rowAt i
    rawOffer words.read (33537-r.lo+k) (r.hi-r.lo) ≤ ((r.hi-400)*middleFee i k:ℕ) := by
  dsimp only at checked ⊢
  have starts := (middle_stage_range first last).2.2.1
  have samePanel : headPanel (middleStage k) (33537-(rowAt i).lo+k) =
      addressPanel (33537-(rowAt i).lo+k-firstScore (middleStage k)) := by
    unfold headPanel addressPanel
    change (_-(firstScore (middleStage k)+2245))/192 = _
    rw [Nat.sub_sub]
    rfl
  have sameChord : middleChord i k =
      headChord (middleStage k) (addressPanel (33537-(rowAt i).lo+k-firstScore (middleStage k))) := by
    have slot : headSlot k = middleStage k := rfl
    simp only [middleChord, unshifted_address, slot, samePanel]
  rw [← sameChord] at checked
  obtain ⟨left,right,selected⟩ := middleWindow_contains i first last
  have raw := ChordWindow.chord_bound (span:=(rowAt i).hi-(rowAt i).lo) left right selected checked
  have chordStart : (middleChord i k).first ≤ 33537-(rowAt i).lo+k := by
    have h := (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1).1
    exact h.trans_le left
  have quoteStart : middleFirstAddress i k ≤ feeAddress (rowAt i).lo k 0 := by
    unfold middleFirstAddress
    rw [unshifted_address, unshifted_address]
    exact max_le (Nat.add_le_add_left starts _) chordStart
  have capped := middleFee_majorizes i k quoteStart
  rw [unshifted_address] at capped
  have positive : 0 < ((middleChord i k).denominator:ℤ) := by unfold HeadChord.denominator; omega
  apply le_of_mul_le_mul_left _ positive
  exact raw.trans (by simpa only [Nat.cast_mul, mul_assoc] using capped)

#print axioms middle_offer_of_chord

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
