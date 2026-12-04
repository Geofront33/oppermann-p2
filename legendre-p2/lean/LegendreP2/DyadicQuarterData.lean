module

public import LegendreP2.DyadicQuarterValue2096
public import LegendreP2.DyadicQuarterValue2097
public import LegendreP2.DyadicQuarterValue2098
public import LegendreP2.DyadicQuarterThin

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
set_option maxRecDepth 120000
set_option maxHeartbeats 400000
attribute [local irreducible] initial run audit projected tailMarks

def baseValue : ℕ→ℕ
  | 2096 => 8782784917420
  | 2097 => 8782868544217
  | 2098 => 8782951739373
  | 2099 => 8783034372305
  | _ => 0

def refundValue : ℕ→ℕ
  | 2096 => 171485776604
  | 2097 => 172289161176
  | 2098 => 173092619128
  | 2099 => 173898668860
  | _ => 0

def tailValue : ℕ→ℕ
  | 2096 => 230974381190
  | 2097 => 229728298136
  | 2098 => 228506462308
  | 2099 => 227289983857
  | _ => 0

theorem row2096 : Verified 2096 8782784917420 171485776604 230974381190 :=
  ⟨Row2096.input,Row2096.output,Row2096.Fees.output,Row2096.seed_eq,
    Row2096.transition,Row2096.fees,Row2096.base_read,Row2096.tail_read,Row2096.refund_read⟩

theorem row2097 : Verified 2097 8782868544217 172289161176 229728298136 :=
  ⟨Row2097.input,Row2097.output,Row2097.Fees.output,Row2097.seed_eq,
    Row2097.transition,Row2097.fees,Row2097.base_read,Row2097.tail_read,Row2097.refund_read⟩

theorem row2098 : Verified 2098 8782951739373 173092619128 228506462308 :=
  ⟨Row2098.input,Row2098.output,Row2098.Fees.output,Row2098.seed_eq,
    Row2098.transition,Row2098.fees,Row2098.base_read,Row2098.tail_read,Row2098.refund_read⟩

theorem four_rows {a : ℕ} (lo : 2096≤a) (hi : a≤2099) :
    Verified a (baseValue a) (refundValue a) (tailValue a) := by
  rcases (show a=2096 ∨ a=2097 ∨ a=2098 ∨ a=2099 by omega) with rfl|rfl|rfl|rfl
  · exact row2096
  · exact row2097
  · exact row2098
  · exact row2099

end LegendreP2.DyadicBlockMachine.Fine.Quarter
