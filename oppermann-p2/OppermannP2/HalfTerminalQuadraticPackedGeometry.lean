import OppermannP2.HalfTerminalQuadraticState

/-! Simplify the quadratic reads on addresses with room for both shifts. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

set_option Elab.async false

theorem twice_weight_lt_residual {g : Group} {s m : ℕ}
    (rebate : 944≤g.score) (room : s+2*g.score ≤ terminalHigh) :
    2*(g.score-944) < (channelResidual s m).toNat := by
  unfold channelResidual terminalHigh at *
  omega

theorem quadratic_second_two {a b M : ℕ} (room : 2*b<a) (hits : 2≤M) :
    let first := firstResidual 2 a b
    secondResidual 2 a first M = if M=2 then 4*first-3*a else 2*first-a := by
  let first := firstResidual 2 a b
  change secondResidual 2 a first M = _
  have fit : first≤a := min_le_left _ _
  have high : 3*a < 4*first := by
    unfold first firstResidual
    simp only [show 2+1=3 by decide]
    by_cases order : a≤(a-b)*3/2
    · rw [min_eq_left order]
      omega
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge order))]
      omega
  have positive : 0<first := by omega
  have ratio : a*3/first=3 := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul positive).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le positive).mpr (by omega)
  simp only [secondResidual,positive.ne',ite_false,bestCount,Nat.ceilDiv_eq_add_pred_div,
    show 2+1=3 by decide,ratio,
    show max 2 3=3 by decide]
  by_cases exactlyTwo : M=2
  · simp only [exactlyTwo,ite_true,show min 2 3=2 by decide]
    omega
  · rw [ite_eq_right exactlyTwo,min_eq_right (show 3≤M by omega)]
    omega

theorem quadratic_residuals_three {a b M : ℕ} (room : 2*b≤a) (positive : 0<a) (hits : 2≤M) :
    firstResidual 3 a b=a ∧ secondResidual 3 a a M=(if M=2 then 0 else a) := by
  constructor
  · unfold firstResidual
    rw [min_eq_left]
    omega
  have ratio : a*4/a=4 := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul positive).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le positive).mpr (by omega)
  simp only [secondResidual,positive.ne',ite_false,bestCount,Nat.ceilDiv_eq_add_pred_div,
    show 3+1=4 by decide,ratio,
    show max 2 4=4 by decide]
  rcases eq_or_lt_of_le hits with rfl | more
  · simp only [ite_true,show min 2 4=2 by decide]
    omega
  rw [ite_eq_right (ne_of_gt more)]
  by_cases exactlyThree : M=3
  · simp only [exactlyThree,show min 3 4=3 by decide]
    omega
  · rw [min_eq_right (show 4≤M by omega)]
    omega

theorem quadratic_first_two_even {g : Group} {i m : ℕ}
    (rebate : 944≤g.score) (room : 2*i+2*g.score≤terminalHigh) :
    let a := (channelResidual (2*i) m).toNat
    let b := g.score-944
    firstResidual 2 a b =
      if 3*b≤a then a else (33065+944*m-b)*3/2-3*i := by
  let a := (channelResidual (2*i) m).toNat
  let b := g.score-944
  change firstResidual 2 a b = _
  have fit : 2*b<a := twice_weight_lt_residual rebate room
  have offset : a=33065+944*m-2*i := by
    unfold a channelResidual
    omega
  unfold firstResidual
  simp only [show 2+1=3 by decide]
  by_cases plateau : 3*b≤a
  · rw [ite_eq_left plateau,min_eq_left (by omega)]
  · rw [ite_eq_right plateau,min_eq_right (by omega)]
    omega

theorem quadratic_second_two_le {a b M : ℕ} (room : 2*b<a) (hits : 2≤M) :
    secondResidual 2 a (firstResidual 2 a b) M≤a := by
  rw [quadratic_second_two room hits]
  have fit : firstResidual 2 a b≤a := min_le_left _ _
  split <;> omega

/-- With room for both shifted products, the two-root offer can use the
same affine second-residual expression for every possible occupancy. -/
theorem quadratic_second_two_affine {a b M : ℕ} (room : 2*b<a) (hits : 2≤M) :
    secondResidual 2 a (firstResidual 2 a b) M ≤ 2*firstResidual 2 a b-a := by
  rw [quadratic_second_two room hits]
  have fit : firstResidual 2 a b ≤ a := min_le_left _ _
  split <;> omega

theorem quadratic_second_two_shared {a b M : ℕ} (room : 2*b<a) (hits : 2≤M) :
    secondResidual 2 a (firstResidual 2 a b) M ≤ firstResidual 2 a b := by
  have tight := quadratic_second_two_affine room hits
  have fit : firstResidual 2 a b ≤ a := min_le_left _ _
  omega

#print axioms twice_weight_lt_residual
#print axioms quadratic_second_two
#print axioms quadratic_residuals_three
#print axioms quadratic_first_two_even
#print axioms quadratic_second_two_le
#print axioms quadratic_second_two_affine
#print axioms quadratic_second_two_shared

end OppermannP2.HalfTerminalQuadratic
