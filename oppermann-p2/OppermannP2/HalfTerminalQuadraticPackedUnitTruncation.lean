import OppermannP2.HalfTerminalQuadraticPackedCache

/-! An ordinary truncated offer using unit-spaced physical addresses. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (Expr bias scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedProgram (slot)

set_option Elab.async false

/-- The array index already is the physical address, including its parity. -/
def residual (m : ℕ) : Expr :=
  .sub (.num (33065+944*(m:ℤ))) .coord

def seedExpr (m : ℕ) (up : Bool) : Expr :=
  .hard (if up then residual m else .sub (.num 0) (residual m)) 0 1 0

theorem seed_at {env : ℕ → ℕ → ℕ} {count s m : ℕ} {base : Table}
    (positive : (env 0 s:ℤ)=base.pos s) (negative : -(env 1 s:ℤ)=base.neg s)
    (up : Bool) :
    unitValue env count s (seedExpr m up)=(TerminalWords.seed base).marks m s up := by
  have same : (33065:ℤ)+944*m-s=channelResidual s m := by
    unfold channelResidual
    ring
  cases up <;> simp [seedExpr,residual,unitValue,TerminalWords.seed,positive,negative,same]

def layer (g : Group) (up : Bool) (m j : ℕ) : Expr :=
  let read := Expr.get (slot (m+j) (flip up j)) (j*g.score)
  if j=0 then read else .term (g.low j) (g.high j) read

def accumulated (g : Group) (up : Bool) (m : ℕ) : ℕ → Expr
  | 0 => layer g up m 0
  | j+1 => .add (accumulated g up m j) (layer g up m (j+1))

private theorem layer_at {env : ℕ → ℕ → ℕ} {count s m j : ℕ} {g : Group}
    {value : ℕ→ℤ} {up : Bool}
    (read : (env (slot (m+j) (flip up j)) (s+j*g.score):ℤ)-bias=
      value j)
    (fits : s+j*g.score < count) :
    unitValue env count s (layer g up m j)=term Grid.Q g value j := by
  by_cases zero : j=0
  · subst j
    have fit : s<count := by simpa using fits
    simp only [Nat.add_zero,Nat.zero_mul] at read
    simp [layer,term,unitValue,fit,read]
  · simp only [layer,term,ite_eq_right zero,unitValue,ite_eq_left fits,read,
      scalarTerm,addterm]

theorem accumulated_terms {env : ℕ → ℕ → ℕ} {count s m j : ℕ} {g : Group}
    {value : ℕ→ℤ} {up : Bool}
    (reads : ∀ k ≤ j, (env (slot (m+k) (flip up k)) (s+k*g.score):ℤ)-bias=value k)
    (fits : s+j*g.score < count) :
    unitValue env count s (accumulated g up m j)=∑ k ∈ range (j+1), term Grid.Q g value k := by
  induction j with
  | zero => simpa only [accumulated,Nat.zero_add,Finset.sum_range_one] using
      (layer_at (up:=up) (reads 0 le_rfl) fits)
  | succ j ih =>
    have oldFits := (Nat.add_le_add_left (Nat.mul_le_mul_right g.score (Nat.le_succ j)) s).trans_lt fits
    have earlier := ih (fun k hk => reads k (hk.trans (Nat.le_succ j))) oldFits
    simp only [accumulated,unitValue,Finset.sum_range_succ,earlier,
      layer_at (up:=up) (reads _ le_rfl) fits]

theorem accumulated_at {env : ℕ → ℕ → ℕ} {count s m j oldWeight : ℕ} {g : Group}
    {old : TerminalWords} {base : Table} {initial up : Bool}
    (reads : ∀ k ≤ j, (env (slot (m+k) (flip up k)) (s+k*g.score):ℤ)-bias=
      old.marks (m+k) (s+k*g.score) (flip up k))
    (fits : s+j*g.score < count) (channel : m+j < 4)
    (noCorrection : old.correction Grid.Q s m j g=0) :
    unitValue env count s (accumulated g up m j)=old.truncated base initial up Grid.Q oldWeight s m j g
      (old.correction Grid.Q s m j g) := by
  rw [TerminalWords.truncated,noCorrection,add_zero]
  apply accumulated_terms _ fits
  intro k hk
  have small : m+k < 4 := by omega
  simpa only [TerminalWords.childAt,ite_eq_left small] using reads k hk

theorem seed_child {base : Table} {s m : ℕ} (live : s≤terminalHigh) (up : Bool) :
    (TerminalWords.seed base).childAt base true 0 s m up=(TerminalWords.seed base).marks m s up := by
  by_cases small : m<4
  · simp [TerminalWords.childAt,small]
  · have anchor : 0≤channelResidual s 3 := by unfold channelResidual terminalHigh at *; omega
    have drift : 0≤channelResidual s m-channelResidual s 3 := by unfold channelResidual; omega
    have target : 0≤channelResidual s m := by omega
    have negative (z : ℤ) (hn : 0≤z) : linear (-z) (base.pos s) (base.neg s)=z*base.neg s := by
      by_cases zero : z=0
      · simp [zero,linear]
      · unfold linear
        rw [ite_eq_right (by omega : ¬0≤-z),neg_neg]
    cases up
    · simp only [TerminalWords.childAt,ite_eq_right small,Bool.false_eq_true,false_and,ite_false,
        TerminalWords.seed,negative _ anchor,negative _ drift,negative _ target]
      ring
    · simp only [TerminalWords.childAt,ite_eq_right small,ite_true,Bool.true_eq_false,and_false,ite_false,
        TerminalWords.seed,linear,ite_eq_left anchor,ite_eq_left drift,ite_eq_left target]
      ring

#print axioms seed_at
#print axioms accumulated_at

end OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation
