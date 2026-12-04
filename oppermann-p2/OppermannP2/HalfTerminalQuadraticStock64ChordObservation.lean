import OppermannP2.HalfTerminalQuadraticStock64ChordQuote
import OppermannP2.HalfTerminalQuadraticStockOldProjectedBlock

/-! Validate the ten shared windows using just the two packed head words. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns (PackedState)

def observeHead (j : ℕ) (words : ℕ × ℕ) : Bool :=
  (List.range 10).all fun p => (middleWindow j p).checkChordPair words (headChord j p)

theorem observeHead_at {j p : ℕ} {words : PackedState} (panel : p < 10)
    (checked : observeHead j words.headWords = true) :
    (middleWindow j p).checkChord words (headChord j p) = true :=
  List.all_eq_true.mp checked p (List.mem_range.mpr panel)

theorem middle_offer_of_observation {words : PackedState} (i : Fin 99) {k : ℕ}
    (first : 5633 ≤ k) (last : k < 8705) (checked : observeHead (middleStage k) words.headWords = true) :
    let r := rowAt i
    rawOffer words.read (33537-r.lo+k) (r.hi-r.lo) ≤ ((r.hi-400)*middleFee i k:ℕ) :=
  middle_offer_of_chord i first last (observeHead_at (middle_panel_lt i first last) checked)

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
