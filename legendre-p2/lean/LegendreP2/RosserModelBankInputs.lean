module

public import LegendreP2.DyadicModelPackets
public import LegendreP2.RosserVectorLayers
public import LegendreP2.Grid
public meta import LegendreP2.DyadicModelPackets

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option maxRecDepth 32000

namespace LegendreP2.Rosser.Groups.ModelBank
open FiniteSieve.SimdWords VectorWords

def length : ℕ := 1148

open Lean Elab Term in
elab "rosserPeaks% " source:term : term => do
  let .lit (.strVal input) ← elabTerm source (some (mkConst ``String)) | throwError "expected a peak table"
  let mut rows : Array (Array Nat) := #[#[]]
  for line in input.trimAscii.toString.splitOn "\n" do
    let some (v::xs):=(line.splitOn " ").mapM String.toNat? | throwError "invalid peak row"
    unless v==rows.size && xs.length==15 do throwError "misplaced peak row"
    rows:=rows.push xs.toArray
  unless rows.size==213 do throwError "incomplete peak table"
  return toExpr rows

def inputs : Array (Array ℕ) := rosserPeaks% (include_str ".."/"dyadic-data"/"rosser-maxima-212.rows")
def peak (v chan : ℕ) := ((inputs[v]?.getD #[])[chan+1]?).getD 0
def cutoff (v : ℕ) := ((inputs[v]?.getD #[])[0]?).getD 0
def cutAt (v j : ℕ) := decide (j<cutoff v)

def seedValue (s j : ℕ) := if 4*s<j then 0 else min (2*Grid.Q) (Grid.upper (32*((4*s-j:ℕ):ℤ)))

def prefixWord (f : ℕ→ℕ) : ℕ→ℕ
  | 0=>0
  | m+1=>(prefixWord f m <<< width)+f m

private theorem unpack {m j : ℕ} (hj:j<m) (f : ℕ→ℕ) (safe:∀i,f i<radix) :
    digit (prefixWord f m) (rev m j)=f j := by
  induction m generalizing j with
  | zero=>omega
  | succ m ih=>
    rw [prefixWord,Nat.shiftLeft_eq,Nat.mul_comm _ (2^width)]
    by_cases last:j=m
    · subst j
      rw [show rev (m+1) m=0 by unfold rev;omega,digit_zero]
      change (radix*prefixWord f m+f m)%radix=f m
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (safe m)]
    · have early:j<m:=by omega
      rw [show rev (m+1) j=rev m j+1 by unfold rev;omega,digit_succ]
      change digit ((radix*prefixWord f m+f m)/radix) (rev m j)=f j
      rw [Nat.mul_add_div (by decide : 0<radix),Nat.div_eq_of_lt (safe m),add_zero,ih early]

def encode (f : ℕ→ℕ) (m : ℕ) := prefixWord f m <<< (width*(length-m))

private theorem decode {m j : ℕ} (l:m≤length) (jok:j<length) (f : ℕ→ℕ) (safe:∀i,f i<radix) :
    digit (encode f m) (rev length j)=if j<m then f j else 0 := by
  have shift:encode f m=prefixWord f m*radix^(length-m):=by rw [encode,Nat.shiftLeft_eq,pow_mul];rfl
  rw [shift,digit_div]
  by_cases e:j<m
  · have split:rev length j=(length-m)+rev m j:=by unfold rev;omega
    rw [if_pos e,split,pow_add,Nat.mul_comm (radix^(length-m)) (radix^rev m j),Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide : 0<radix)),←digit_div]
    exact unpack e f safe
  · rw [if_neg e]
    have lt:rev length j<length-m:=by unfold rev;omega
    obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le' (show rev length j+1≤length-m by omega)
    rw [h,pow_add,pow_succ]
    have factor:prefixWord f m*(radix^k*(radix^(rev length j)*radix))=
        (prefixWord f m*radix^k*radix)*radix^(rev length j) := by ring
    rw [factor,Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0<radix)),Nat.mul_mod_left]

def seed (chan : ℕ) : Words :=
  let w:=if chan=0 then 0 else encode (seedValue (chan+2)) (min length (4*(chan+2)+1))
  ⟨w,w⟩

theorem seed_profile {chan j : ℕ} (pos:0<chan) (hj:j<length) (b : Bool) :
    (seed chan).cell length b j=seedValue (chan+2) j := by
  have safe (i : ℕ) : seedValue (chan+2) i<radix:=by
    unfold seedValue;split
    · decide
    · exact (min_le_left ..).trans_lt (by decide)
  have value : (seed chan).cell length b j=digit (encode (seedValue (chan+2)) (min length (4*(chan+2)+1))) (rev length j) := by
    cases b <;>simp [seed,Words.cell,Words.side,show chan≠0 by omega]
  rw [value,decode (min_le_left ..) hj _ safe]
  split
  · rfl
  · rename_i h;simp [seedValue,show 4*(chan+2)<j by omega]

structure Frozen where
  e : Array ℕ
  f : Array ℕ
  rho : ℕ
  tail : Bool
  deriving DecidableEq, Lean.ToExpr

def freeze (c : Packet) : Frozen :=
  ⟨Array.ofFn (fun i:Fin 19=>c.ell i),Array.ofFn (fun i:Fin 19=>c.fail i),c.rho,c.tail⟩

def Frozen.restore (data : Frozen) (c : Packet) : Packet :=
  ⟨fun i=>if h:i<data.e.size then data.e[i] else c.ell i,fun i=>if h:i<data.f.size then data.f[i] else c.fail i,data.rho,data.tail⟩

theorem restored (c : Packet) : (freeze c).restore c=c := by
  have get (g : ℕ→ℕ) : (fun i=>if h:i<(Array.ofFn (fun t:Fin 19=>g t)).size then
      (Array.ofFn (fun t:Fin 19=>g t))[i] else g i)=g := by
    funext i;split <;>simp
  cases c with
  | mk e f r t=>
    change Packet.mk _ _ r t=Packet.mk e f r t
    exact congrArg₂ (fun u w=>Packet.mk u w r t) (get e) (get f)

open Lean Elab Term in
elab "rosserPackets%" : term => return toExpr (Array.ofFn (fun v:Fin 213=>freeze (DyadicRosserSchedule.packet v)))
def packets : Array Frozen := rosserPackets%
def getPacket (v : ℕ) := packets[v]?.getD ⟨#[],#[],0,false⟩
def restoredPacket (v : ℕ) := (getPacket v).restore (DyadicRosserSchedule.packet v)

end LegendreP2.Rosser.Groups.ModelBank
