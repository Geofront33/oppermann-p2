import OppermannP2.HalfJointImplicitReplayProgram
import Batteries.Tactic.OpenPrivate

/-! The kernel checks a proposed packed state at each step of an implicit
stage block. Candidate states can be supplied by the archived executable. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Lean Meta Elab Command
open LegendreP2.Joint.Packed
open private stateDecl checked someState nameFor from OppermannP2.HalfJointImplicitReplayProgram

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private partial def packLanes (lanes : Array ℕ) (first count : ℕ) : ℕ :=
  if count ≤ 16 then Id.run do
    let mut w := 0
    for j in [:count] do
      w := w ||| (lanes[first+j]! <<< (160*j))
    return w
  else
    let mid := count/2
    packLanes lanes first mid ||| ((packLanes lanes (first+mid) (count-mid)) <<< (160*mid))

private def denseState (bytes : ByteArray) (i : ℕ) : LegendreP2.Joint.Packed.State := Id.run do
  let mut words := #[]
  for col in [:6] do
    let offset := (i*6+col)*7660*8
    let lanes := (Array.range 7660).map fun j => Id.run do
      let mut raw := 0
      for b in [:8] do
        raw := raw ||| (bytes[offset+j*8+b]!.toNat <<< (8*b))
      return if col<2 then raw else if raw≥2^63 then bias+raw-2^64 else bias+raw
    words := words.push (packLanes lanes 0 lanes.size)
  return ⟨⟨words[0]!,words[1]!⟩,words[2]!,words[3]!,words[4]!,words[5]!⟩

elab "implicitDenseStages% " file:str "," first:num "," count:num : command => liftTermElabM do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "data" / file.getString)
  let width := 6*7660*8
  let len := count.getNat
  unless 0 < len && len ≤ 32 && bytes.size == (len+1)*width do
    throwError "invalid complete stage block"
  let a := first.getNat
  let ns ← getCurrNamespace
  let mut src ← stateDecl (nameFor ns "state" a) (denseState bytes 0)
  if a==0 then
    checked (ns++`started) (mkApp2 (mkConst ``Family.start) (mkConst ``shape) (mkConst ``roughWord)) (someState src)
  for i in [:len] do
    let stage := a+i
    let dest ← stateDecl (nameFor ns "state" (stage+1)) (denseState bytes (i+1))
    checked (nameFor ns "step" stage)
      (mkApp4 (mkConst ``Family.update) (mkConst ``shape) (mkConst ``roughWord) src
        (mkApp (mkConst ``group) (mkNatLit stage))) (someState dest)
    src := dest

end OppermannP2.HalfJoint.ImplicitJoint
