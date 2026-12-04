module

public import LegendreP2.GreavesWheelPacked

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.Wheel.Full
open Finset FiniteSieve
open SimdWords (digit radix)
set_option maxRecDepth 100000
set_option maxHeartbeats 700000

def primes : Finset ℕ := {2,3,5,7,11}
def classes := (residues 2310 primes).image (fun r : ℕ=>(r:ℤ))
def points := tile 2310 classes

@[noinline] def joinChunks (hi lo cut : ℕ) := (hi <<< cut)+lo

open Lean in
/-- Small natural literals keep native-code emission linear in the length of
the packed word while retaining ordinary kernel reduction. -/
partial def wordExpr (x : ℕ) : Expr := Id.run do
  if x.log2<4096 then return mkNatLit x
  let cut:=(x.log2+1)/2
  let mask:=(1 <<< cut)-1
  return mkApp3 (mkConst ``joinChunks) (wordExpr (x >>> cut))
    (wordExpr (x &&& mask)) (mkNatLit cut)

open Lean Meta Elab Term in
elab "fullWheelWord%" : term => do
  let mut bits:=0
  for k in [:2310] do
    if Nat.gcd k 2310=1 then
      for t in [:3] do bits:=bits ||| (1 <<< (160*(2+2*k+4620*t)))
  return wordExpr bits

def pointWord : ℕ := fullWheelWord%

open Lean Meta Elab Term in
elab "wheelLimits% " side:num : term => do
  let left:=side.getNat
  unless left<2 do throwError "expected lower or upper"
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source path"
  let bytes←IO.FS.readBinFile (dir/".."/"greaves-data"/"wheel2310.bin")
  unless bytes.size=4622*8 do throwError "wrong wheel data length"
  let mut word:=0
  for t in [:4622] do
    let j:=4621-t
    let mut v:=0
    for b in [:4] do v:=v ||| (bytes[8*j+4*left+b]!.toNat <<< (8*b))
    word:=(word <<< 32) ||| v
  return wordExpr word

def lowers : ℕ := wheelLimits% 0
def uppers : ℕ := wheelLimits% 1
def boundAt (word j : ℕ) := (word >>> (32*j))%2^32
def lower := boundAt lowers
def upper := boundAt uppers

theorem sizes (j : ℕ) : lower j<radix ∧ upper j<radix := by
  exact ⟨(Nat.mod_lt _ (by decide : 0<2^32)).trans (by decide),(Nat.mod_lt _ (by decide : 0<2^32)).trans (by decide)⟩

end LegendreP2.Greaves.Wheel.Full
