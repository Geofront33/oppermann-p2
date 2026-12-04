module

public import LegendreP2.DyadicMethodWords

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Trace
open PriceWords
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- The natural word of each of the five estimators. The grid mantissas are
an explicit argument so the same arithmetic can run against a checked cache. -/
def complete (U : ℤ → ℕ) (a p t factor : ℕ) : ℕ :=
  let d : ℤ := (p:ℤ)+t
  let diag := PriceWords.scaled 255 (U (128*d-64*p-16*a)) 100
  let hi := PriceWords.scaled 55 (U (128*d-64*t-12*a)) 10
  let lo := PriceWords.scaled 2782 (U (128*d-20*a)) 100
  diag + times (root factor) hi + times (root (root factor)) lo

def trunc (U : ℤ → ℕ) (a p t j pos neg : ℕ) : ℕ :=
  let d : ℤ := (p:ℤ)+t
  let x := U (128*d-64*j-16*a)
  let y := U (128*d-64*t+32*j-32*p-12*a)
  let z := U (128*d+32*p-32*j-20*a)
  let len := root (rational 1 1 + U (128*((j:ℤ)-p)))
  times len (norm3 (PriceWords.scaled 255 x 100) (PriceWords.scaled 810 (times (root pos) y) 100)
    (PriceWords.scaled 2620 (times (root neg) z) 100))

def formula (U : ℤ → ℕ) (a i r m : ℕ) : Method i r → ℕ
  | .direct =>
    let z : ℤ := 128*((i:ℤ)+r)-16*a
    times (times (rational 1001 (690*i)) m) (min (U z) (PriceWords.scaled 100 (U (2*z)) 99))
  | .completeModulus => times (root (times (rational 1001 (690*i)) m)) (complete U a r i m)
  | .completePrime =>
    let p := rational 1001 (690*i)
    times (root (times p m)) (complete U a i r p)
  | .truncateModulus len =>
    times (root (times (rational 1001 (690*i)) m))
      (trunc U a r i (len.val+1) (rational 4 15) (rational 4 3))
  | .truncatePrime len =>
    let j := len.val+1
    let up := min (rational 4 15) (PriceWords.scaled 385 (min (rational 1 1) (rational 200 (69*j))) 1000)
    let dn := min (rational 4 3) (U (-16*(j:ℤ)) + rational 1600 (207*j))
    times (root (times m (rational 1001 (690*i)))) (trunc U a i r j up dn)

attribute [local irreducible] PriceWords.times PriceWords.root PriceWords.norm3 PriceWords.scaled
  PriceWords.rational Grid.upper in
theorem formula_eq {a i r m : ℕ} (hi : 0 < i) (choice : Method i r) :
    formula Grid.upper a i r m choice=(readMethod hi a m choice).word := by
  cases choice with
  | direct => exact Eq.refl _
  | completeModulus => exact Eq.refl _
  | completePrime => exact Eq.refl _
  | truncateModulus x => exact Eq.refl _
  | truncatePrime x => exact Eq.refl _

open Lean Meta Elab Term in
elab "traceMantissas%" : term => do
  let cells := (List.range 128).map fun j => mkNatLit (Grid.cell j).2
  mkAppM ``List.toArray #[←mkListLit (mkConst ``Nat) cells]

def mantissas : Array ℕ := traceMantissas%
private theorem mantissas_eq : ∀ j : Fin 128, mantissas[j.val]?.getD 0 = (Grid.cell j.val).2 :=
  by decide +kernel

def fastUpper (z : ℤ) : ℕ :=
  let k := z/128
  if 0≤k then (mantissas[(z%128).toNat]?.getD 0)*2^k.toNat
  else if 44≤(-k).toNat then 1 else Elementary.up (mantissas[(z%128).toNat]?.getD 0) (2^(-k).toNat)

theorem fastUpper_eq : fastUpper = Grid.upper := by
  funext z
  have h := mantissas_eq ⟨(z%128).toNat,by omega⟩
  simp only [fastUpper,Grid.upper,h]

theorem price_eq {a i r m : ℕ} (hi : 0 < i) (choice : Method i r) :
    formula fastUpper a i r m choice=(readMethod hi a m choice).word := by
  rw [fastUpper_eq,formula_eq hi]

end LegendreP2.DyadicBlockMachine.Trace
