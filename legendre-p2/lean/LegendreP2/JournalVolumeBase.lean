module
public import LegendreP2.NestedSmallProduct
public meta import LegendreP2.NestedSmallProduct

@[expose] public section
namespace LegendreP2.JournalVolume
open CompletePrimes NestedSmallProduct

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

/-- A dyadic slice of the certified prime bitmap. -/
private def part (k a : ℕ) := (bits >>> a) % 2^(2^k)

private theorem append {k a : ℕ} {s mid e : Bounds} (nz : part (k+1) a ≠ 0)
    (left : scan k a (part k a) s = mid)
    (right : scan k (a+2^k) (part k (a+2^k)) mid = e)
    (ml : part (k+1) a % 2^(2^k) = part k a)
    (mr : part (k+1) a >>> 2^k = part k (a+2^k)) :
    scan (k+1) a (part (k+1) a) s = e := by
  apply combine nz <;> simpa only [ml,mr]

open Lean Meta Elab Command in
private partial def chunk (k a m : ℕ) (s : Bounds) : TermElabM (Bounds × Expr) := do
  let point (v : Bounds) := mkAppM ``Prod.mk #[mkNatLit v.1,mkNatLit v.2]
  let mExpr (k a : ℕ) := mkApp2 (mkConst ``part) (mkNatLit k) (mkNatLit a)
  let (v,h) ← if k≤12 then do
      let v := scan k a m s
      pure (v,←mkEqRefl (←point v))
    else do
      let half := 2^(k-1)
      let (l,hl) ← chunk (k-1) a (m%2^half) s
      let (v,hr) ← chunk (k-1) (a+half) (m >>> half) l
      let nz ← mkDecideProof (←mkAppM ``Ne #[mExpr k a,mkNatLit 0])
      let proof := mkAppN (mkConst ``append) #[mkNatLit (k-1),mkNatLit a,←point s,←point l,←point v,
        nz, hl, hr, ← mkEqRefl (mExpr (k-1) a), ← mkEqRefl (mExpr (k-1) (a+half))]
      pure (v,proof)
  let name := Name.str (←getCurrNamespace) s!"part_{k}_{a}"
  let type ← mkEq (mkApp4 (mkConst ``scan) (mkNatLit k) (mkNatLit a) (mExpr k a) (←point s)) (←point v)
  addDecl (.thmDecl {name,levelParams:=[],type,value:=h})
  return (v, mkConst name)

open Lean Elab Command in
elab "checkJournalProduct" : command => liftTermElabM do
  let _ ← chunk 22 0 (bits%2^limit) (2^60,2^60)

checkJournalProduct

private theorem rounded :
    (scan 22 0 (bits % 2^limit) (2^60,2^60)).1 = 42447883614880862 := by
  have h := part_22_0
  have mask : part 22 0 = bits % 2^limit := by
    unfold part
    rw [Nat.shiftRight_zero]
    rfl
  have seed : ((1152921504606846976,1152921504606846976):Bounds) = (2^60,2^60) := by decide +kernel
  rw [mask,seed] at h
  exact congrArg Prod.fst h

/-- Product of the primes below 2^22, with each multiplication rounded down
at scale 2^60 as in the finite calculation of Section 1.2. -/
theorem base : (42447883614880862:ℝ) ≤ (2:ℝ)^60 * BlockSieve.V (primeSet limit) := by
  have hx (p : ℕ) (hp : p ∈ primeList limit) := ((primeList_spec le_rfl p).mp hp).2
  have result := (list_bounds (primeList limit) hx (2^60,2^60) ((2^60:ℕ):ℝ) le_rfl le_rfl).1
  have value : ((primeList limit).foldl step (2^60,2^60)).1 = 42447883614880862 := by
    simpa only [primeList,scan_list] using rounded
  rw [value] at result
  have prod : ((primeList limit).map factor).prod = BlockSieve.V (primeSet limit) := by
    rw [←List.prod_toFinset factor (primeList_sorted _).nodup, primeList_set le_rfl]
    rfl
  rw [prod] at result
  exact_mod_cast result

end LegendreP2.JournalVolume
