import OppermannP2.Analytic.CompactThetaFastCount

/-! Three coarse prime counts on the checked four-million-bit sieve. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.CompletePrimes

set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2100000

private theorem count_zero (k : ℕ) : countBits k 0 = 0 := by simp [countBits_spec]

private theorem join_counts {k m l r v : ℕ} (hl : countBits k (m%2^(8*2^k))=l)
    (hr : countBits k (m >>> (8*2^k))=r) (both : l+r=v) : countBits (k+1) m=v := by
  rw [countBits,hl,hr,both]

private theorem count_with_room {k extra m : ℕ} (fit : m < 2^(8*2^k)) :
    countBits (k+extra) m=countBits k m := by
  induction extra with
  | zero => rfl
  | succ j ih =>
    have fitsLarger : m < 2^(8*2^(k+j)) := fit.trans_le
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k j))))
    rw [show k+(j+1)=(k+j)+1 by omega,countBits,Nat.mod_eq_of_lt fitsLarger,
      Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt fitsLarger,count_zero,add_zero,ih]

private theorem compact_count {top k extra v : ℕ} (ht : top≤limit)
    (width : top=8*2^k) (split : 19=k+extra) (checked : countBits k (bits%2^top)=v) :
    (primeSet top).card=v := by
  rw [cardinal top ht,split,count_with_room (m:=bits%2^top) (k:=k)
    (by rw [←width]; exact Nat.mod_lt _ (Nat.two_pow_pos _)),checked]

set_option compiler.relaxedMetaCheck true

open Lean Meta Elab Term in
private partial def checkCount (tag : Name) (a k m : ℕ) : TermElabM (ℕ × Expr) := do
  let name := Name.str tag s!"a{a}k{k}"
  let (count, proof) ← if m == 0 then
      pure (0, mkApp (mkConst ``count_zero) (mkNatLit k))
    else if k ≤ 8 then do
      let count := CompactThetaCount.fastCountBits k m
      pure (count, mkAppN (mkConst ``Eq.trans [.succ .zero]) #[mkConst ``Nat,
        mkApp2 (mkConst ``countBits) (mkNatLit k) (mkNatLit m),
        mkApp2 (mkConst ``CompactThetaCount.fastCountBits) (mkNatLit k) (mkNatLit m),
        mkNatLit count,
        ← mkEqSymm (mkApp2 (mkConst ``CompactThetaCount.fastCountBits_eq) (mkNatLit k) (mkNatLit m)),
        ← mkEqRefl (mkNatLit count)])
    else do
      let width := 8 * 2^(k-1)
      let (left, hl) ← checkCount tag a (k-1) (m%2^width)
      let (right, hr) ← checkCount tag (a+width) (k-1) (m >>> width)
      let count := left+right
      pure (count, mkAppN (mkConst ``join_counts)
        #[mkNatLit (k-1), mkNatLit m, mkNatLit left, mkNatLit right,
          mkNatLit count, hl, hr, ← mkEqRefl (mkNatLit count)])
  let type ← mkEq (mkApp2 (mkConst ``countBits) (mkNatLit k) (mkNatLit m)) (mkNatLit count)
  addDecl (.thmDecl {name, type, value := proof, levelParams := []})
  return (count, mkConst name)

open Lean Meta Elab Term in
private partial def count_prefix (top count : ℕ) : TermElabM Expr := do
  let k := top.log2-3
  let tag := Name.str `OppermannP2.HalfTerminalFive s!"earlyPrimes{top}"
  let (v, certificate) ← checkCount tag 0 k (bits % 2^top)
  unless v == count do
    throwError "checked prime count {v} does not equal {count}"
  let topExpr := mkNatLit top
  let room ← mkDecideProof (← mkAppM ``LE.le #[topExpr,mkNatLit limit])
  let term := mkAppN (mkConst ``compact_count) #[topExpr,mkNatLit k,mkNatLit (19-k),
    mkNatLit count,room,←mkEqRefl topExpr,←mkEqRefl (mkNatLit 19),certificate]
  return term

open Lean Elab Term in
elab "earlyPrimeCount% " top:num count:num : term => count_prefix top.getNat count.getNat

theorem early_prime_count_18 : (primeSet (2^18)).card=23000 := earlyPrimeCount% 262144 23000

theorem early_prime_count_19 : (primeSet (2^19)).card=43390 := earlyPrimeCount% 524288 43390

theorem early_prime_count_20 : (primeSet (2^20)).card=82025 := earlyPrimeCount% 1048576 82025

#print axioms early_prime_count_18
#print axioms early_prime_count_19
#print axioms early_prime_count_20

end OppermannP2.HalfTerminalFive
