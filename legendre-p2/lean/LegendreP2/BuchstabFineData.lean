module

public import LegendreP2.BuchstabTableTree
public import LegendreP2.BuchstabCacheSound

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.BuchstabTwoCut.Fine.Data
open FiniteSieve
open BuchstabRead (Words)
open Packed (Pair)

open Lean Meta Elab Term in
elab "halfbitTree% " k:num "," side:num : term => do
  let some dir := (System.FilePath.mk (←getFileName)).parent | throwError "source directory required"
  let bytes ← IO.FS.readBinFile (dir/".."/"simd-data"/"buchstab-halfbits.bin")
  unless bytes.size==23*2*4096*7 do throwError "incorrect half-bit snapshot length"
  let base := (k.getNat*2+side.getNat)*4096
  let rec build (a len : ℕ) : Expr := Id.run do
    if len≤64 then
      let mut out := 0
      for j in [:len] do
        for b in [:7] do
          out := out ||| (bytes[7*(base+a+j)+b]!.toNat <<< (160*j+8*b))
      return mkApp (mkConst ``Words.leaf) (mkNatLit out)
    let n := len/2
    return mkApp3 (mkConst ``Words.split) (mkNatLit n) (build a n) (build (a+n) (len-n))
  termination_by len
  decreasing_by all_goals omega
  return build 0 4096

set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section
def trees : ℕ → Words×Words
  | 0 => (halfbitTree% 0,0, halfbitTree% 0,1)
  | 1 => (halfbitTree% 1,0, halfbitTree% 1,1)
  | 2 => (halfbitTree% 2,0, halfbitTree% 2,1)
  | 3 => (halfbitTree% 3,0, halfbitTree% 3,1)
  | 4 => (halfbitTree% 4,0, halfbitTree% 4,1)
  | 5 => (halfbitTree% 5,0, halfbitTree% 5,1)
  | 6 => (halfbitTree% 6,0, halfbitTree% 6,1)
  | 7 => (halfbitTree% 7,0, halfbitTree% 7,1)
  | 8 => (halfbitTree% 8,0, halfbitTree% 8,1)
  | 9 => (halfbitTree% 9,0, halfbitTree% 9,1)
  | 10 => (halfbitTree% 10,0, halfbitTree% 10,1)
  | 11 => (halfbitTree% 11,0, halfbitTree% 11,1)
  | 12 => (halfbitTree% 12,0, halfbitTree% 12,1)
  | 13 => (halfbitTree% 13,0, halfbitTree% 13,1)
  | 14 => (halfbitTree% 14,0, halfbitTree% 14,1)
  | 15 => (halfbitTree% 15,0, halfbitTree% 15,1)
  | 16 => (halfbitTree% 16,0, halfbitTree% 16,1)
  | 17 => (halfbitTree% 17,0, halfbitTree% 17,1)
  | 18 => (halfbitTree% 18,0, halfbitTree% 18,1)
  | 19 => (halfbitTree% 19,0, halfbitTree% 19,1)
  | 20 => (halfbitTree% 20,0, halfbitTree% 20,1)
  | 21 => (halfbitTree% 21,0, halfbitTree% 21,1)
  | 22 => (halfbitTree% 22,0, halfbitTree% 22,1)
  | _ => (.leaf 0,.leaf 0)

def packed (i : ℕ) : Pair := ⟨(trees i).1.value,(trees i).2.value⟩
def table (i : ℕ) : Table := ⟨fun s=>(trees i).1.cell s,fun s=>-((trees i).2.cell s:ℤ)⟩

theorem cells (i s : ℕ) : (table i).pos s=(SimdWords.digit (packed i).a s:ℤ) ∧
    (table i).neg s= -(SimdWords.digit (packed i).b s:ℤ) := by
  simp only [table,packed,Words.cell_eq,and_self]

end
end LegendreP2.BuchstabTwoCut.Fine.Data
