import WordKernel
import Lean

namespace OppermannP2.CoupledLattice.Packed

open Lean Meta Elab Term
open LegendreP2.FiniteSieve.SimdWords (width)
open LegendreP2.Joint.Packed (bias)

private def littleEndian (bytes : ByteArray) (offset count : ℕ) : ℕ :=
  (List.range count).foldl (fun v j => v + (bytes[offset+j]!.toNat <<< (8*j))) 0

private partial def concatenate (digitBits : ℕ) (read : ℕ → ℕ) (start count : ℕ) : ℕ :=
  if count ≤ 16 then
    (List.range count).foldl (fun v i => v + (read (start+i) <<< (digitBits*i))) 0
  else
    let half := count / 2
    concatenate digitBits read start half +
      (concatenate digitBits read (start+half) (count-half) <<< (digitBits*half))

private def spread (value : ℕ) : ℕ :=
  (List.range 8).foldl (fun v j => if value.testBit j then v + (1 <<< (width*j)) else v) 0

private def decode (kind : ℕ) (bytes : ByteArray) (offset count : ℕ) : ℕ :=
  if kind = 2 then
    concatenate (8*width) (fun i => spread bytes[offset+i]!.toNat) 0 count
  else
    concatenate width (fun i =>
      let n := littleEndian bytes (offset+8*i) 8
      if kind = 0 then n else if n < 2^63 then bias+n else bias-(2^64-n)) 0 (count/8)

private def readPacked (file : String) : TermElabM (Array Expr) := do
  let raw ← IO.FS.readBinFile file
  if raw.size < 4 then throwError "truncated packed input header"
  let num := littleEndian raw 0 4
  let mut offset := 4
  let mut words := #[]
  for _ in [:num] do
    if raw.size-offset < 5 then throwError "truncated packed input record"
    let kind := raw[offset]!.toNat
    let count := littleEndian raw (offset+1) 4
    offset := offset+5
    if 2 < kind || (kind < 2 && count%8 ≠ 0) || raw.size-offset < count then
      throwError "invalid packed input record"
    words := words.push (mkRawNatLit (decode kind raw offset count))
    offset := offset+count
  if offset ≠ raw.size then throwError "trailing packed input bytes"
  return words

/-- The loader proposes packed literals. The later equality is checked by the kernel. -/
elab "packedInputs%" file:str : term => do
  let start ← IO.monoNanosNow
  let words ← readPacked file.getString
  let answer ← mkAppM ``List.toArray #[← mkListLit (mkConst ``Nat) words.toList]
  IO.println s!"packed binary load: {((← IO.monoNanosNow)-start)/1000} microseconds"
  return answer

private initialize packedFiles : IO.Ref (Std.HashMap String (Array Expr)) ← IO.mkRef {}

/-- A cached binary record is inserted as a raw natural literal for each reference. -/
elab "packedColumn%" file:str index:num : term => do
  let path := file.getString
  let cache ← packedFiles.get
  let words ← match cache[path]? with
    | some found => pure found
    | none => do
      let start ← IO.monoNanosNow
      let data ← readPacked path
      packedFiles.modify (fun old => old.insert path data)
      IO.println s!"packed binary load: {((← IO.monoNanosNow)-start)/1000} microseconds"
      pure data
  let some word := words[index.getNat]? | throwError "packed column outside input archive"
  return word

/-- Time only the kernel declaration, without binary loading or Lean imports. -/
elab "packedCheck%" label:str : term <= expected => do
  unless expected.isAppOfArity ``Eq 3 && !expected.hasMVar do
    throwError "expected a closed packed-block equality"
  let args := expected.getAppArgs
  let value := mkApp2 (mkConst ``Eq.refl expected.getAppFn.constLevels!) args[0]! args[2]!
  let name ← mkFreshUserName `certifiedPackedBlock
  let start ← IO.monoNanosNow
  addDecl (.thmDecl {name, levelParams:=[], type:=expected, value})
  IO.println s!"{label.getString}: {((← IO.monoNanosNow)-start)/1000} microseconds"
  return mkConst name

end OppermannP2.CoupledLattice.Packed
