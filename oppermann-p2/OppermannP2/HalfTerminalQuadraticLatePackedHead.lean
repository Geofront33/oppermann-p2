import OppermannP2.HalfTerminalQuadraticLatePackedScan

/-! A packed mask certifies both head words at every requested absolute address. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2.FiniteSieve
open SimdWords (digit digit_and digit_drop digit_lt drop radix)
open LegendreP2.Joint.Packed (bias view)

structure LateHeadReads where
  start : ℕ
  mask : ℕ
  hard : ℕ
  marked : ℕ

def LateHeadReads.select (reads : LateHeadReads) (address : ℕ) : Option (ℕ × ℤ) :=
  let i := address-reads.start
  if reads.start ≤ address ∧ digit reads.mask i=radix-1 then
    some (digit reads.hard i,view reads.marked i)
  else none

def LateHeadReads.accepts (reads : LateHeadReads) (words : PackedState) : Bool :=
  decide ((drop words.hardWords.a reads.start &&& reads.mask) = reads.hard ∧
    (drop (words.marks 0 true) reads.start &&& reads.mask) = reads.marked)

private theorem masked_lane {full mask expected i : ℕ} (equation : (full &&& mask) = expected)
    (lane : digit mask i = radix-1) : digit full i = digit expected i := by
  rw [←equation,digit_and,lane,radix,Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (digit_lt full i)).symm

theorem LateHeadReads.sound {reads : LateHeadReads} {words : PackedState} {address hard : ℕ} {marked : ℤ}
    (accepted : reads.accepts words=true) (chosen : reads.select address=some (hard,marked)) :
    words.read.hard.pos address = hard ∧ words.read.marks 0 address true = marked := by
  dsimp only [select] at chosen
  split at chosen
  next lane =>
    obtain ⟨earlier,selected⟩ := lane
    cases Option.some.inj chosen
    have both := of_decide_eq_true accepted
    have pos := masked_lane both.1 selected
    have weight := masked_lane both.2 selected
    rw [digit_drop,Nat.add_sub_of_le earlier] at pos weight
    exact ⟨congrArg (fun d : ℕ => (d:ℤ)) pos,congrArg (fun d : ℕ => (d:ℤ)-bias) weight⟩
  next => contradiction

#print axioms LateHeadReads.sound

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
