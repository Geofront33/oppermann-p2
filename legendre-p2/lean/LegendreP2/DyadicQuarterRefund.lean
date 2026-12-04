module

public import LegendreP2.DyadicFineDiagonalTotals
public import LegendreP2.DyadicQuarterFees

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open BlockSieve Finset
set_option maxHeartbeats 500000
set_option maxRecDepth 24000
attribute [local irreducible] run

abbrev Ledger := Pair×(ℕ×ℕ)
def orderedBook (r : Ledger) : Record := (r.1,r.2.1)
def diagonalBook (r : Ledger) : Record := (r.1,r.2.2)

def advance (v : ℕ) (r : Ledger) : Option Ledger := do
  let w←run 4241 (4*v) r.1 4
  return (w,r.2.1+fineRowFee (v+1) w,r.2.2+diagonalFee (v+1) (projected w false ((v+1)+(v+1))))

/-- Each stage uses one physical word for the disjoint and diagonal boxes. -/
def audit (lo : ℕ) (s : Ledger) : ℕ→Option Ledger
  | 0=>some s
  | j+1=>(audit lo s j).bind (advance (lo+j))

theorem audit_join {lo i j : ℕ} {x y z : Ledger} (l : audit lo x i=some y)
    (r : audit (lo+i) y j=some z) : audit lo x (i+j)=some z := by
  induction j generalizing z with
  | zero=>obtain rfl:=Option.some.inj r;simpa using l
  | succ j ih=>
    simp only [audit,Option.bind_eq_some_iff] at r ⊢
    obtain ⟨p,h,next⟩:=r
    refine ⟨p,ih h,?_⟩
    exact Eq.mp (congrArg (fun k=>advance k p=some z) (Nat.add_assoc lo i j)) next

theorem two_books {lo j : ℕ} {s out : Ledger} (h : audit lo s j=some out) :
    watch lo (orderedBook s) j=some (orderedBook out) ∧
      diagWatch lo (diagonalBook s) j=some (diagonalBook out) := by
  induction j generalizing out with
  | zero => obtain rfl:=Option.some.inj h;exact ⟨rfl,rfl⟩
  | succ j ih =>
    simp only [audit,advance,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨r,prior,w,hw,rfl⟩:=h
    obtain ⟨left,right⟩:=ih prior
    rw [watch,diagWatch,left,right]
    simp only [bind,Option.bind_some,orderedBook,diagonalBook,hw,pure,true_and]

attribute [local irreducible] audit watch diagWatch Word

theorem refund {C : ℝ} (hd : Cutpoints.Dusart56 C) (theta : DyadicPrimeMass.Theta4)
    {n : ℕ} (hn : 0<n) {w : Pair} (state : Word 16 n 4241 (prefixPrimes 212) w)
    {u : Ledger} (run : audit 212 (w,0,0) 100=some u) :
    ((u.2.1+u.2.2:ℕ):ℝ)*1027*firstScale n≤
      (S:ℝ)*∑m∈Dyadic.survivors n 2096,WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  obtain ⟨x,y⟩:=@two_books 212 100 (w,0,0) u run
  have l:=(@watch_sound C hd theta n 100 (w,0) (orderedBook u) hn state rfl x).2
  have r:=(@diagWatch_sound C hd theta n 100 (w,0) (diagonalBook u) hn state rfl le_rfl y).2
  have h:=mul_le_mul_of_nonneg_left (combine_refunds n 100 hn le_rfl) (Nat.cast_nonneg (α:=ℝ) S)
  rw [mul_add] at h
  exact (by simpa only [orderedBook,diagonalBook,Nat.cast_add,add_mul] using add_le_add l r :
    ((u.2.1+u.2.2:ℕ):ℝ)*1027*firstScale n≤_).trans h

end LegendreP2.DyadicBlockMachine.Fine.Quarter
