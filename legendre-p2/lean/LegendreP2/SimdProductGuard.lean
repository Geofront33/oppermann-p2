module

public import LegendreP2.SimdWordBounds

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

/-- The 80-bit input and 70-bit multiplier bound imply both 159-bit
operand guards of the rounded product. -/
def mulDiv80 (K a c : ℕ) (up : Bool) : Option ℕ :=
  if !fits K 80 a || 2^70≤c then none else
    let offset:=if up then 2^43-1 else 0
    some (extract K (a*c+splat K offset) 43 117)

theorem mulDiv80_eq (K a c : ℕ) (up : Bool) :
    mulDiv80 K a c up=checkedMulDiv K a c up := by
  unfold mulDiv80 checkedMulDiv
  split
  · rfl
  · rename_i good
    have inputs : fits K 80 a=true ∧ c<2^70 := by
      simpa only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_or,not_le,Bool.not_eq_false] using good
    have prod:=mul_fits (t:=159) (by decide) (by decide : 80+70≤159) inputs.1 inputs.2
    have rounding : fits K 159 (splat K (if up then 2^43-1 else 0))=true :=
      splat_fits _ _ _ (by decide) (by cases up <;> decide)
    simp only [checkedAdd,prod,rounding,Bool.and_self,if_true,bind,Option.bind_some]
    rfl

end LegendreP2.FiniteSieve.SimdWords
