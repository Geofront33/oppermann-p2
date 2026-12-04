import OppermannP2.HalfTerminalQuadraticSnapshot
import OppermannP2.HalfTerminalQuadraticWheel

/-! Exact address-local reads for terminal stage replay and two physical examples. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve
open private hardAfter from OppermannP2.HalfTerminalQuadraticUpdate

set_option maxRecDepth 60000
attribute [local irreducible] step

/-- The two hard offers at one live address, without materializing an output row. -/
private def hardAtTop (top Q M : ℕ) (g : Group) (old : Table) (s : ℕ) : ℤ × ℤ :=
  let ordinary := best Q top g old true s
  let one := old.neg (s+g.score)
  let first := if s+g.score ≤ top then
    min ordinary (occupiedPrice Q M g (old.pos s) one) else ordinary
  let positive := if 2 ≤ g.size ∧ s+2*g.score ≤ top then
    let two := old.pos (s+2*g.score)
    min first (min (price Q 2 g (old.pos s) one two) (price Q 3 g (old.pos s) one two))
  else first
  (positive,best Q top g old false s)

private theorem hardAfter_at (top Q M : ℕ) (g : Group) (old : Table) {s : ℕ}
    (fits : s ≤ top) :
    (hardAfter top Q M g old).pos s = (hardAtTop top Q M g old s).1 ∧
      (hardAfter top Q M g old).neg s = (hardAtTop top Q M g old s).2 := by
  have live : s < top+1 := Nat.lt_succ_of_le fits
  simp only [hardAfter,hardAtTop,step,Array.getElem?_eq_getElem,
    Array.size_ofFn,live,Array.getElem_ofFn,Option.getD_some,and_self]

def hardAt (Q M : ℕ) (g : Group) (old : Table) (s : ℕ) : ℤ × ℤ :=
  hardAtTop terminalHigh Q M g old s

theorem terminalHardAfter_at (Q M : ℕ) (g : Group) (old : Table) {s : ℕ}
    (fits : s ≤ terminalHigh) :
    (terminalHardAfter Q M g old).pos s = (hardAt Q M g old s).1 ∧
      (terminalHardAfter Q M g old).neg s = (hardAt Q M g old s).2 :=
  hardAfter_at terminalHigh Q M g old fits

/-- The marked read at one address depends on the updated hard table only there. -/
def markAt (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m : ℕ) : ℤ :=
  let bounds := hardAt Q M g old.hard s
  let hard : Table := ⟨fun _ => bounds.1,fun _ => bounds.2⟩
  nextMark (fun j t u => localMark old base hard initial u Q level previousWeight t j M g)
    hard m s up

theorem TerminalWords.advance_mark_local (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) {s : ℕ} (fits : s ≤ terminalHigh) (m : ℕ) :
    (old.advance base initial Q level previousWeight M g).marks m s up =
      markAt old base initial up Q level previousWeight M g s m := by
  obtain ⟨pos,neg⟩ := terminalHardAfter_at Q M g old.hard fits
  dsimp only [TerminalWords.advance,markAt]
  induction m with
  | zero => simp only [nextMark.eq_1,localMark,fallbackAt,pos,neg]
  | succ m ih =>
    simp only [nextMark.eq_2,ih]
    simp only [localMark,fallbackAt,neighborAt,pos,neg]

namespace Pilot

def firstHard : Group :=
  ⟨474,1,(#[8796093022208,676622540169][·]?.getD 0),
    (#[8796093022208,676622540170][·]?.getD 0)⟩

def firstMarked : Group :=
  ⟨1601,4,(#[8796093022208,6055318670,1561539,178,0][·]?.getD 0),
    (#[8796093022208,6055318671,1564502,180,1][·]?.getD 0)⟩

/-- The three predecessor addresses used by the selected score-1601 check. -/
def markedInput : Table :=
  ⟨fun s => if s = 30845 then 928407851367 else
       if s = 32446 then 1804278757735 else if s = 34047 then 351843720888320 else 0,
    fun s => if s = 30845 then -144973557527 else 0⟩

def firstHardAt : ℤ × ℤ := hardAt Grid.Q 1 firstHard terminalWheel 31000

def firstMarkedAt : (ℤ × ℤ) × List (ℤ × ℤ) :=
  let old := TerminalWords.seed markedInput
  let mark (up : Bool) (m : ℕ) := markAt old markedInput true up Grid.Q 0 0 4 firstMarked 30845 m
  (hardAt Grid.Q 4 firstMarked markedInput 30845,List.range 4 |>.map (fun m => (mark true m,mark false m)))

theorem firstHard_checked : firstHardAt = (1687163005841,-1687162389702) := by
  decide +kernel

def firstMarkedOutput : (ℤ × ℤ) × List (ℤ × ℤ) :=
  ((928407851367,-143731473931),
   [(2061065430034740,-319899921049813),(2937482441725188,-455582432440932),
    (3813899453415636,-591264943832051),(4690316465106084,-726947455223169)])

theorem firstMarked_checked : firstMarkedAt = firstMarkedOutput := by decide +kernel

#print axioms firstHard_checked
#print axioms firstMarked_checked

end Pilot
end OppermannP2.HalfTerminalQuadratic
