module

public import LegendreP2.SimdImplementation
public import LegendreP2.SimdReadLiterals

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.BuchstabRead
open Packed (Pair)
open SimdWords

/-- A short final shift is enough to look up a lane in a large table.
The tree's packing certifies every leaf against a single master word. -/
inductive Words where
  | leaf (v : ℕ)
  | split (leftSize : ℕ) (left right : Words)

def Words.value : Words → ℕ
  | .leaf v => v
  | .split s l r => mix s l.value (r.value <<< (width*s))

def Words.cell : Words → ℕ → ℕ
  | .leaf v,i => digit v i
  | .split s l r,i => if i<s then l.cell i else r.cell (i-s)

theorem Words.cell_eq (t : Words) (i : ℕ) : t.cell i = digit t.value i := by
  induction t generalizing i with
  | leaf => rfl
  | split s l r il ir =>
    simp only [Words.cell,Words.value,mix_get]
    split_ifs with lo
    · exact il i
    · rw [ir,show i=s+(i-s) by omega] 
      simp only [Nat.add_sub_cancel_left,←digit_drop,drop,Nat.shiftLeft_shiftRight]

open Lean Meta Elab Term in
elab "buchstabTree% " k:num "," side:num : term => do
  let some directory := (System.FilePath.mk (←getFileName)).parent | throwError "source directory is missing"
  let data ← IO.FS.readBinFile (directory / ".." / "simd-data" / "buchstab-snapshots.bin")
  let count := 13688
  unless data.size == 17*2*count*7 do throwError "invalid snapshot length"
  let base := ((k.getNat-8)*2+side.getNat)*count
  let rec build (a len : ℕ) : Expr := Id.run do
    if len≤16 then
      let mut v := 0
      for j in [:len] do
        for b in [:7] do
          v := v ||| (data[7*(base+a+j)+b]!.toNat <<< (160*j+8*b))
      return mkApp (mkConst ``Words.leaf) (mkNatLit v)
    let s := len/2
    return mkApp3 (mkConst ``Words.split) (mkNatLit s) (build a s) (build (a+s) (len-s))
  termination_by len
  decreasing_by all_goals omega
  return build 0 count

set_option maxRecDepth 50000
set_option maxHeartbeats 0
noncomputable section
def data18 : Words×Words := (buchstabTree% 18,0,buchstabTree% 18,1)
def data19 : Words×Words := (buchstabTree% 19,0,buchstabTree% 19,1)
def data20 : Words×Words := (buchstabTree% 20,0,buchstabTree% 20,1)
def data21 : Words×Words := (buchstabTree% 21,0,buchstabTree% 21,1)
def data22 : Words×Words := (buchstabTree% 22,0,buchstabTree% 22,1)
def data23 : Words×Words := (buchstabTree% 23,0,buchstabTree% 23,1)
def data24 : Words×Words := (buchstabTree% 24,0,buchstabTree% 24,1)

def trees (k : ℕ) : Words×Words := [data18,data19,data20,data21,data22,data23,data24].getD (k-18) (.leaf 0,.leaf 0)

def packed (k : ℕ) : Pair := ⟨(trees k).1.value,(trees k).2.value⟩

def table (k : ℕ) : Table :=
  ⟨fun i => if i≤13687 then ((trees k).1.cell i:ℤ) else 0,
   fun i => if i≤13687 then -((trees k).2.cell i:ℤ) else 0⟩

theorem table_eq (k : ℕ) : table k=Simd.clipped Simd.words 13687 (packed k) := by
  apply congrArg₂ Table.mk <;> funext i <;> simp [table,Simd.clipped,Simd.wordTable,Simd.words,packed,Words.cell_eq]

end
end LegendreP2.FiniteSieve.BuchstabRead
