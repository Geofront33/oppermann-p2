module

public import LegendreP2.SimdProductGuard
public import LegendreP2.SimdMinGuard
public import LegendreP2.SimdImplementation
public import LegendreP2.JointSignedWords

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd
open SimdWords

/-- Packed operations whose product and comparison guards use the
already-verified operand bounds. -/
def leanWords : Ops := { words with mulDiv:=mulDiv80, min:=min158 }

theorem leanWords_eq : leanWords=words := by
  have prod : mulDiv80=checkedMulDiv := funext (fun K=>funext fun a=>funext fun c=>funext fun up=>mulDiv80_eq K a c up)
  have mn : min158=guardedMin := funext (fun K=>funext fun a=>funext fun b=>min158_eq K a b)
  simp only [leanWords,prod,mn,words]

end LegendreP2.FiniteSieve.Simd

namespace LegendreP2.Joint.Packed
open FiniteSieve.SimdWords

def leanParts (K a : ℕ) : Option (ℕ×ℕ) := do
  let z←min158 K a (biasWord K)
  let pos←checkedSub K a z
  let neg←checkedSub K (biasWord K) z
  return (pos,neg)

theorem leanParts_eq : leanParts=parts := by
  funext K a
  simp only [leanParts,parts,min158_eq]

def leanScale (K lo high w : ℕ) : Option ℕ := do
  let p←leanParts K w
  let u←mulDiv80 K p.1 high true
  let l←mulDiv80 K p.2 lo false
  offset K u l

theorem leanScale_eq : leanScale=scale := by
  funext K lo high w
  simp only [leanScale,scale,leanParts_eq,mulDiv80_eq]

end LegendreP2.Joint.Packed
