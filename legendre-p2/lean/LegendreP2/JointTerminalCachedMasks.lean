module

public import LegendreP2.SimdCachedOps
public meta import LegendreP2.SimdCachedOps
public meta import LegendreP2.SimdWords

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.Simd.Cache
open SimdWords Lean Elab Term

@[noinline] def combine (n low high : ℕ) := low ||| (high <<< (width*n))

/-- Short repeated leaves preserve VM execution without converting a
multi-megabit constant to one enormous decimal numeral for C codegen. -/
private partial def broadcast (value len : ℕ) : Expr :=
  if len≤32 then mkNatLit (splat len value)
  else
    let m:=len/2
    let l:=broadcast value m
    let r:=if len-m=m then l else broadcast value (len-m)
    mkApp3 (mkConst ``combine) (mkNatLit m) l r

elab "terminalCache%" : term => do
  let vals : Array ℕ:=#[1,2^80-1,2^117-1,2^158-1,2^159-1,2^158,2^43-1,Simd.bias,Joint.Packed.bias]
  return mkAppN (mkConst ``Masks.mk) (vals.map (fun n=>broadcast n 34176))

elab "terminalCacheLiterals%" : term => do
  let s:=make 34176
  return mkAppN (mkConst ``Masks.mk) (#[s.unit,s.bits80,s.bits117,s.bits158,s.bits159,s.high,s.rounding,s.hardBias,s.signedBias].map mkNatLit)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

/-- Computable masks for the production terminal window. -/
def terminal : Masks := terminalCache%

/-- Literal fields for receipts checked by kernel reduction. -/
noncomputable def literal : Masks := terminalCacheLiterals%

theorem terminal_eq : terminal=make 34176 := by decide +kernel
theorem literal_eq : literal=make 34176 := by decide +kernel

theorem terminal_words : words 34176 terminal=leanWords := terminal_eq ▸ words_eq 34176
theorem literal_words : words 34176 literal=leanWords := literal_eq ▸ words_eq 34176

end LegendreP2.FiniteSieve.Simd.Cache
