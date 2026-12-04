import OppermannP2.HalfTerminalQuadraticPackedAffineCheck
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import OppermannP2.HalfTerminalQuadraticPackedWindow

/-! One masked affine check bounds the physical hard and marking words on every selected lane. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (bias)
open OrdinaryPackedRuns (PackedState)

set_option Elab.async false

structure ChordWindow where
  first : ℕ
  count : ℕ
  mask : ℕ

def ChordWindow.scale (w : ChordWindow) : ℕ := max 1 (w.count-1)

def ChordWindow.endpoint (w : ChordWindow) (intercept step : ℤ) : ℤ :=
  intercept+((w.count-1:ℕ):ℤ)*step

def ChordWindow.checkLine (w : ChordWindow) (packed : ℕ) (intercept step : ℤ) : Bool :=
  let last := w.endpoint intercept step
  decide (w.count≤256 ∧ 0≤last ∧ last.toNat<radix ∧ step.natAbs<2^128) &&
    PackedAffineCheck.checkMasked w.count w.mask (windowWord w.first w.count packed)
      w.scale last.toNat step

theorem ChordWindow.line_bound {w : ChordWindow} {packed i : ℕ} {intercept step : ℤ}
    (live : i<w.count) (selected : digit w.mask i=radix-1)
    (checked : w.checkLine packed intercept step=true) :
    (w.scale:ℤ)*digit packed (w.first+i) ≤ intercept+(i:ℤ)*step := by
  obtain ⟨valid, test⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨length, last, endBound, small⟩ := of_decide_eq_true valid
  have scaleFit : w.scale<2^32 := by unfold scale; omega
  have bound := PackedAffineCheck.checkMasked_sound live length endBound small scaleFit selected test
  rw [windowWord_digit _ _ _ live, Int.toNat_of_nonneg last] at bound
  have difference : ((w.count-1-i:ℕ):ℤ)=((w.count-1:ℕ):ℤ)-i := by omega
  rw [difference, endpoint] at bound
  linarith only [bound, sub_mul ((w.count-1:ℕ):ℤ) (i:ℤ) step]

def ChordWindow.checkPair (w : ChordWindow) (words : ℕ × ℕ)
    (hard mark hardStep markStep : ℤ) : Bool :=
  w.checkLine words.1 hard hardStep && w.checkLine words.2 (mark+(w.scale:ℤ)*bias) markStep

def ChordWindow.check (w : ChordWindow) (words : PackedState)
    (hard mark hardStep markStep : ℤ) : Bool :=
  w.checkPair (words.hardWords.a, words.marks 0 true) hard mark hardStep markStep

theorem ChordWindow.raw_bound {w : ChordWindow} {words : PackedState} {i span : ℕ}
    {hard mark hardStep markStep : ℤ} (live : i<w.count) (selected : digit w.mask i=radix-1)
    (checked : w.check words hard mark hardStep markStep=true) :
    (w.scale:ℤ)*rawOffer words.read (w.first+i) span ≤
      mark+(span:ℤ)*hard+(i:ℤ)*(markStep+(span:ℤ)*hardStep) := by
  obtain ⟨hardCheck, markCheck⟩ := Bool.and_eq_true_iff.mp checked
  have hardBound := line_bound live selected hardCheck
  have markBound := line_bound live selected markCheck
  have scaled := mul_le_mul_of_nonneg_left hardBound (show 0 ≤ (span:ℤ) by exact_mod_cast Nat.zero_le span)
  change (w.scale:ℤ)*(((digit (words.marks 0 true) (w.first+i):ℕ):ℤ)-bias+
    (span:ℤ)*digit words.hardWords.a (w.first+i)) ≤ _
  nlinarith only [markBound, scaled]

#print axioms ChordWindow.raw_bound

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
