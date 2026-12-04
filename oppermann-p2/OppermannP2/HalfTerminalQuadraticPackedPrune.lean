import LegendreP2.JointTerminalSharedExpr

/-! Eliminate branches outside a retained packed address window. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.Joint.Packed (Expr)
open LegendreP2.Joint.Terminal.Machine (unitValue)

def prunePackedWindow (count : ℕ) : Expr → Expr
  | .num z => .num z
  | .coord => .coord
  | .get column shift => .get column shift
  | .add a b => .add (prunePackedWindow count a) (prunePackedWindow count b)
  | .sub a b => .sub (prunePackedWindow count a) (prunePackedWindow count b)
  | .least a b => .least (prunePackedWindow count a) (prunePackedWindow count b)
  | .term low high a => .term low high (prunePackedWindow count a)
  | .hard a pos neg shift => .hard (prunePackedWindow count a) pos neg shift
  | .left cut a b =>
    if cut=0 then prunePackedWindow count b
    else if count ≤ cut then prunePackedWindow count a
    else .left cut (prunePackedWindow count a) (prunePackedWindow count b)

theorem prunePackedWindow_value {count i : ℕ} (live : i < count) (regs : ℕ → ℕ → ℕ) (e : Expr) :
    unitValue regs count i (prunePackedWindow count e)=unitValue regs count i e := by
  induction e with
  | num | coord | get => rfl
  | add a b ihA ihB => simp only [prunePackedWindow,unitValue,ihA,ihB]
  | sub a b ihA ihB => simp only [prunePackedWindow,unitValue,ihA,ihB]
  | least a b ihA ihB => simp only [prunePackedWindow,unitValue,ihA,ihB]
  | term _ _ a ih => simp only [prunePackedWindow,unitValue,ih]
  | hard a _ _ _ ih => simp only [prunePackedWindow,unitValue,ih]
  | left cut a b ihA ihB =>
    by_cases empty : cut=0
    · subst cut
      simpa only [prunePackedWindow,ite_true,unitValue,Nat.not_lt_zero,ite_false] using ihB
    by_cases full : count ≤ cut
    · simpa only [prunePackedWindow,ite_eq_right empty,ite_eq_left full,unitValue,
        ite_eq_left (live.trans_le full)] using ihA
    · simp only [prunePackedWindow,ite_eq_right empty,ite_eq_right full,unitValue,ihA,ihB]

#print axioms prunePackedWindow_value

end OppermannP2.HalfTerminalQuadratic
