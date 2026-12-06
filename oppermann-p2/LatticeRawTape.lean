import Lean

/-! Raw packed tapes carry natural numbers only. Loading a checkpoint need
not import the analytic proof or Mathlib. -/
namespace MarkKernelPilot

open Lean Elab Term

structure LatticeRawTape where
  upper : Nat
  lower : Nat
  marked : Array Nat
  demanded : Array Nat

namespace LatticeRawTape

def length : Nat := 34048
def bits : Nat := 160
def bias : Nat := 2^72

private def readLE64 (bytes : ByteArray) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun z j => z + (bytes[8*offset+j]!.toNat <<< (8*j))) 0

private partial def pack (read : Nat → Nat) (stride start count : Nat) : Nat :=
  if count ≤ 16 then
    (List.range count).foldl (fun z i => z + (read (start+i) <<< (stride*i))) 0
  else
    let first := count/2
    pack read stride start first + (pack read stride (start+first) (count-first) <<< (stride*first))

private def column (raw : ByteArray) (lane : Nat) : Nat :=
  pack (fun i =>
    let u := readLE64 raw (lane*length+i)
    let z : Int := if u<2^63 then u else (u:Int)-2^64
    if lane=0 then z.toNat else if lane=1 then (-z).toNat else (z+bias).toNat) bits 0 length

private def mask (raw : ByteArray) (lane : Nat) : Nat :=
  pack (fun i => if raw[lane*length+i]! == 1 then 1 else 0) 1 0 length

private def load (frame : System.FilePath) (keep : Option System.FilePath) : TermElabM Expr := do
  let raw ← IO.FS.readBinFile frame
  unless raw.size == 76*length do throwError "invalid lattice frame size"
  let markArray ← match keep with
    | none => Lean.Meta.mkArrayLit (mkConst ``Nat) []
    | some _ => do
      let columns := (List.range 6).map fun lane => mkRawNatLit (column raw (lane+2))
      Lean.Meta.mkArrayLit (mkConst ``Nat) columns
  let demandArray ← match keep with
    | none => Lean.Meta.mkArrayLit (mkConst ``Nat) []
    | some path => do
      let demanded ← IO.FS.readBinFile path
      unless demanded.size == 6*length do throwError "invalid lattice demand-mask size"
      Lean.Meta.mkArrayLit (mkConst ``Nat) ((List.range 6).map fun lane => mkRawNatLit (mask demanded lane))
  return mkAppN (mkConst ``LatticeRawTape.mk) #[mkRawNatLit (column raw 0),mkRawNatLit (column raw 1),markArray,demandArray]

elab "latticeRawSeed%" frame:str : term => load frame.getString none

elab "latticeRawFrame%" frame:str keep:str : term => load frame.getString (some keep.getString)

end LatticeRawTape
end MarkKernelPilot
