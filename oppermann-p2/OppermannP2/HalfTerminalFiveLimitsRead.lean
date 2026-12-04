import OppermannP2.HalfTerminalFiveObservation
import Lean

/-! Decode proposed debit ceilings. Their validity is checked on the actual packed stage. -/

namespace OppermannP2.HalfTerminalFive

open Lean Elab Term

private def little (data : ByteArray) (offset bytes : Nat) : Nat :=
  (List.range bytes).foldl (fun acc k => acc + ((data.get! (offset+k)).toNat <<< (8*k))) 0

private def encodeLimits (grid : Array Nat) : Nat → Nat → Nat
  | _,0 => 0
  | first,1 => grid[first]!
  | first,k+2 =>
    let half := (k+2)/2
    encodeLimits grid first half + (encodeLimits grid (first+half) (k+2-half) <<< (160*half))
termination_by _ k => k
decreasing_by all_goals omega

private def loadLimits (file : String) : IO Lean.Expr := do
  let data ← IO.FS.readBinFile file
  unless data.size % 11=0 do throw (IO.userError "incomplete five-column ceiling record")
  let broad := 2^72+2^71
  let count := 34176
  let mut narrow := Array.replicate count broad
  let mut wide := Array.replicate count broad
  for i in [:data.size/11] do
    let offset := 11*i
    let span := little data offset 1
    let address := little data (offset+1) 2
    let ceiling := little data (offset+3) 8
    unless address≤34047 && (span=4 || span=16) do
      throw (IO.userError "incorrect ceiling address or row width")
    if span=4 then narrow := narrow.set! address (2^72+ceiling)
    else wide := wide.set! address (2^72+ceiling)
  return mkApp2 (mkConst ``Limits.mk)
    (mkRawNatLit (encodeLimits narrow 0 count)) (mkRawNatLit (encodeLimits wide 0 count))

elab "fiveLimits%" file:str : term => loadLimits file.getString

end OppermannP2.HalfTerminalFive
