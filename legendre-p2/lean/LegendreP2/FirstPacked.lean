module

public import LegendreP2.PackedSieve
public meta import LegendreP2.FiniteSieve
public meta import LegendreP2.Grid

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.Packed

def firstTop : ℕ := 4735
def firstX (s : ℕ) := Grid.upper ((s:ℤ)-4223)
def firstSeed := seed Grid.Q firstX

def pack (f : ℕ→ℕ) (s : ℕ) : ℕ→ℕ
  | 0 => f s
  | k+1 =>
    let width := 2^k
    pack f s k + ((pack f (s+width) k) <<< (56*width))

def packTable (t : Table) : Pair :=
  ⟨pack (fun s => if s≤firstTop then (t.pos s).toNat else 0) 0 13,
   pack (fun s => if s≤firstTop then (-t.neg s).toNat else 0) 0 13⟩

open Lean Elab Term in
elab "packedSeed%" : term => do
  let a := packTable firstSeed
  return mkApp2 (mkConst ``Pair.mk) (mkNatLit a.a) (mkNatLit a.b)

def initial : Pair := packedSeed%

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem initial_agrees : Agree firstTop firstSeed initial :=
  init_agree firstTop 13 firstSeed initial (by decide) (by decide +kernel)

end LegendreP2.FiniteSieve.Packed
