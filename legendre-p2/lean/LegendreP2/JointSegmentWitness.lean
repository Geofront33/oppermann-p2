module

public import LegendreP2.JointPrimeSegments
public meta import LegendreP2.JointPrimeSegments
public meta import LegendreP2.CompletePrimes

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.PrimeSegments
open Lean Meta Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blockWidth : ℕ := 2^20
def atBlock (j : ℕ) := word (j*blockWidth) blockWidth

open CompletePrimes

elab "jointSmallFactorMask%" : term => return mkNatLit (bits%2^8194)
def factors : ℕ := jointSmallFactorMask%
set_option exponentiation.threshold 100000 in
private theorem factor_identity : factors=bits%2^8194 := rfl

private theorem factor_spec {p : ℕ} (small : p<8194) : factors.testBit p=true ↔ p.Prime := by
  rw [factor_identity,Nat.testBit_mod_two_pow]
  simp only [small,decide_true,Bool.true_and]
  exact bits_spec (by unfold limit;omega)

def fastMarked (base w a : ℕ) : ℕ→ℕ
  | 0=>if factors.testBit a then stripeAt base w a else 0
  | k+1=>fastMarked base w a k ||| fastMarked base w (a+2^k) k

private theorem fast_eq (base w : ℕ) (k a : ℕ) (room : a+2^k≤8194) :
    fastMarked base w a k=marked base w a k := by
  induction k generalizing a with
  | zero =>
    have p : a<8194 := by simp only [pow_zero] at room;omega
    have eqv : factors.testBit a=true ↔ smallPrime a=true := (factor_spec p).trans (smallPrime_spec a).symm
    simp only [fastMarked,marked,eqv]
  | succ k ih =>
    simp only [fastMarked,marked]
    rw [ih a (by rw [pow_succ] at room;omega),ih (a+2^k) (by rw [pow_succ] at room;omega)]

def fastWord (i : ℕ) := complement (fastMarked (i*blockWidth) blockWidth 2 13) blockWidth

theorem fastWord_eq (i : ℕ) : atBlock i=fastWord i := by
  unfold atBlock word fastWord
  rw [fast_eq _ _ _ _ (by decide)]

/-- The proposed bitmap is a literal. Its entire binary expansion is checked
against the translated divisor sieve by definitional reduction. -/
elab "jointPrimeSegment% " j:num : command => liftTermElabM do
  let i:=j.getNat
  unless decide (4 ≤ i ∧ i < 64) do throwError "segment outside the extended prime bank"
  let value:=mkNatLit (fastWord i)
  let ns←getCurrNamespace
  let bits:=ns++`bits
  addDecl (forceExpose := true) (.defnDecl {name:=bits,type:=mkConst ``Nat,value,levelParams:=[],safety:=.safe,hints:=.regular 1})
  let claim←mkEq (mkApp (mkConst ``atBlock) (mkNatLit i)) (mkConst bits)
  let p:=mkAppN (mkConst ``Eq.trans [.succ .zero]) #[mkConst ``Nat,mkApp (mkConst ``atBlock) (mkNatLit i),
    mkApp (mkConst ``fastWord) (mkNatLit i),value,mkApp (mkConst ``fastWord_eq) (mkNatLit i),←mkEqRefl value]
  addDecl (.thmDecl {name:=ns++`verified,type:=claim,value:=p,levelParams:=[]})

end LegendreP2.Joint.PrimeSegments
