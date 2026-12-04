module

public import LegendreP2.SimdReadout

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.SimdReadData
set_option maxRecDepth 10000
set_option maxHeartbeats 0
open Packed (Pair)

@[noinline] def join (lo hi bits : ℕ) := lo ||| (hi <<< bits)

open Lean Elab Term in
private partial def packedTerm (b : ByteArray) (a n : ℕ) : Expr := Id.run do
  if n ≤ 24 then
    let mut out := 0
    for j in [:n] do
      let mut value := 0
      for t in [:7] do
        value := value ||| (b[7*(a+j)+t]!.toNat <<< (8*t))
      out := out ||| (value <<< (160*j))
    return mkNatLit out
  let k := n/2
  return mkApp3 (mkConst ``join) (packedTerm b a k) (packedTerm b (a+k) (n-k)) (mkNatLit (160*k))

/- Snapshot bytes are witnesses. A separate kernel equation checks each
encoded state against the real sieve computation. -/
open Lean Meta Elab Term in
elab "snapshotWord% " exp:num "," lane:num : term => do
  let source := System.FilePath.mk (← getFileName)
  let some parent := source.parent | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (parent / ".." / "simd-data" / "snapshots.bin")
  let K := 11560
  unless bytes.size == 12*2*K*7 do throwError "unexpected snapshot length"
  let j := exp.getNat-8
  return packedTerm bytes ((2*j+lane.getNat)*K) K

def w8 : Pair := ⟨snapshotWord% 8,0,snapshotWord% 8,1⟩
def w9 : Pair := ⟨snapshotWord% 9,0,snapshotWord% 9,1⟩
def w10 : Pair := ⟨snapshotWord% 10,0,snapshotWord% 10,1⟩
def w11 : Pair := ⟨snapshotWord% 11,0,snapshotWord% 11,1⟩
def w12 : Pair := ⟨snapshotWord% 12,0,snapshotWord% 12,1⟩
def w13 : Pair := ⟨snapshotWord% 13,0,snapshotWord% 13,1⟩
def w14 : Pair := ⟨snapshotWord% 14,0,snapshotWord% 14,1⟩
def w15 : Pair := ⟨snapshotWord% 15,0,snapshotWord% 15,1⟩
def w16 : Pair := ⟨snapshotWord% 16,0,snapshotWord% 16,1⟩
def w17 : Pair := ⟨snapshotWord% 17,0,snapshotWord% 17,1⟩
def w18 : Pair := ⟨snapshotWord% 18,0,snapshotWord% 18,1⟩
def w19 : Pair := ⟨snapshotWord% 19,0,snapshotWord% 19,1⟩

/-- The input is the actual cutoff exponent k, 8 through 19. -/
def snapshot (k : ℕ) : Pair := [w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19].getD (k-8) ⟨0,0⟩

end LegendreP2.FiniteSieve.SimdReadData
