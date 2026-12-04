module

public import LegendreP2.GreavesFirstTrace

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.First
open FiniteSieve Lean Meta Elab Term
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def valueAt (bytes : ByteArray) (i : ℕ) := Id.run do
  let mut n := 0
  for j in [:6] do n := n ||| (bytes[6*i+j]!.toNat <<< (8*j))
  return n

private def priceFile (source : String) : IO ByteArray := do
  let some parent := (System.FilePath.mk source).parent | throw (IO.userError "missing source directory")
  let bytes ← IO.FS.readBinFile (parent / ".." / "greaves-data" / "first_prices.bin")
  unless bytes.size==6*(Y-Z) do throw (IO.userError "invalid price witness length")
  return bytes

elab "firstPriceArray%" : term => do
  let bs ← priceFile (←getFileName)
  let vals := (List.range (Y-Z)).map fun i=>mkNatLit (valueAt bs i)
  mkAppM ``List.toArray #[←mkListLit (mkConst ``Nat) vals]

def pricesRecorded : Array ℕ := firstPriceArray%

elab "firstNarrow%" : term => do
  let xs := narrow.map fun d=>mkAppN (mkConst ``Descriptor.mk) (#[d.a,d.b,d.X,d.U,d.count,d.total].map mkNatLit)
  mkListLit (mkConst ``Descriptor) xs

def compactNarrow : List Descriptor := firstNarrow%
theorem compactNarrow_eq : narrow=compactNarrow := by decide +kernel

def packetGroups := compactNarrow.map Descriptor.group++broader
def expected (j : ℕ) := (pricesRecorded.extract (32*j) (32*(j+1))).toList
def RightPacket (w : Pair) (j : ℕ) := packet w packetGroups (Z+32*j)=some (expected j)
def Checked (w : Pair) (a : ℕ) : ℕ→Prop
  | 0 => True
  | k+1 => Checked w a k ∧ RightPacket w (a+k)

theorem checked_at {w : Pair} {a len i : ℕ} (h : Checked w a len) (hi : i<len) : RightPacket w (a+i) := by
  induction len with
  | zero => omega
  | succ k ih =>
    by_cases eq : i=k
    · simpa [eq] using h.2
    · exact ih h.1 (by omega)

theorem checked_join {w : Pair} {a x y : ℕ} (p : Checked w a x) (q : Checked w (a+x) y) :
    Checked w a (x+y) := by
  induction y with
  | zero => exact p
  | succ k ih =>
    exact ⟨ih q.1,by simpa [Nat.add_assoc] using q.2⟩

open Command in
elab "greavesPackets% " start:num "," len:num " from " w:term : command => liftTermElabM do
  let a:=start.getNat;let n:=len.getNat
  unless 0<n && a+n≤416 do throwError "invalid packet range"
  let ns ← getCurrNamespace
  let word ← Term.elabTerm w (some (mkConst ``Pair))
  let bs ← priceFile (←getFileName)
  let mut chain : Expr := Lean.mkConst ``True.intro
  for i in [:n] do
    let j:=a+i
    let l:=32*j
    let nums:=(List.range (min 32 (Y-Z-l))).map fun k=>mkNatLit (valueAt bs (l+k))
    let v ← mkListLit (mkConst ``Nat) nums
    let somev ← mkAppM ``Option.some #[v]
    let eq := mkApp2 (mkConst ``RightPacket) word (mkNatLit j)
    let chk := ns++Name.mkSimple s!"packet{j}"
    addDecl (.thmDecl {name:=chk,type:=eq,value:=←mkEqRefl somev,levelParams:=[]})
    let ty := mkApp3 (mkConst ``Checked) word (mkNatLit a) (mkNatLit (i+1))
    let jn := ns++Name.mkSimple s!"checkedThrough{j}"
    let both := mkApp4 (mkConst ``And.intro) (mkApp3 (mkConst ``Checked) word (mkNatLit a) (mkNatLit i)) eq chain (mkConst chk)
    addDecl (.thmDecl {name:=jn,type:=ty,value:=both,levelParams:=[]})
    chain := mkConst jn
  let name := ns++`checkedRange
  addDecl (.thmDecl {name,type:=mkApp3 (mkConst ``Checked) word (mkNatLit a) (mkNatLit n),value:=chain,levelParams:=[]})

end LegendreP2.Greaves.First
