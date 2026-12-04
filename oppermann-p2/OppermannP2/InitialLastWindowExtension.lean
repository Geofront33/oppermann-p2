import OppermannP2.InitialWideFrontier
import Batteries.Tactic.OpenPrivate

/-! Reuse the final prime window with the width test at its upper endpoint. -/

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck
open private of_half_witnesses from OppermannP2.InitialCertificate

/-- Use the prime chosen from the base window to price the length directly
at `b`. The term `step * gap * b` is its entire rounding allowance. -/
theorem of_local_window_upper_width {lo hi cap gap step a b : ℕ}
    (base : PrimeWindow 0 cap gap) (localWindow : PrimeWindow a b step)
    (ha : 0 < a) (hab : a ≤ b) (hcap : (hi+1)^2 < cap*b)
    (hspan : gap*a*b ≤ lo^2*(b-a))
    (hwidth : step*(hi+3)*lo + step*gap*b < lo*b)
    {n : ℕ} (htwo : 2 ≤ n) (hn : lo ≤ n) (hu : n ≤ hi) : HoldsAt n := by
  apply of_half_witnesses
  intro x xlo xhi
  have hb := ha.trans_le hab
  have cap_bound := xhi.trans_lt ((Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2).trans_lt hcap)
  obtain ⟨p,hp,hp₁,hp₂⟩ := base (x/b) (Nat.zero_le _)
    ((Nat.div_lt_iff_lt_mul hb).mpr cap_bound)
  have span := hspan.trans (Nat.mul_le_mul_right (b-a) ((Nat.pow_le_pow_left hn 2).trans xlo))
  have atLower : (x/b+gap)*a*b ≤ x*b := calc
    _ = (x/b*b)*a + gap*a*b := by ring
    _ ≤ x*a+x*(b-a) := Nat.add_le_add (Nat.mul_le_mul_right a (Nat.div_mul_le_self x b)) span
    _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le hab]
  have pla : p*a ≤ x := (Nat.mul_le_mul_right a hp₂).trans
    (Nat.le_of_mul_le_mul_right atLower hb)
  have pua : x < p*b := (Nat.div_lt_iff_lt_mul hb).mp hp₁
  let rate := step*(hi+3)
  have fits : rate ≤ b := by
    have lt : rate*lo < b*lo := by
      rw [Nat.mul_comm b lo]
      exact (Nat.le_add_right ..).trans_lt hwidth
    exact (Nat.lt_of_mul_lt_mul_right lt).le
  have leftover : rate*lo+(b-rate)*lo = lo*b := by
    rw [← Nat.add_mul, Nat.add_sub_of_le fits, Nat.mul_comm]
  have debt : step*gap*b < (b-rate)*n := by
    have charged := hwidth
    change rate*lo+step*gap*b < lo*b at charged
    rw [← leftover] at charged
    exact (Nat.lt_of_add_lt_add_left charged).trans_le (Nat.mul_le_mul_left _ hn)
  have positional : step*x ≤ rate*n := calc
    _ ≤ step*((n+1)^2) := Nat.mul_le_mul_left _ xhi
    _ ≤ step*(n*(hi+3)) := Nat.mul_le_mul_left _
      ((by nlinarith only [htwo] : (n+1)^2 ≤ n*(n+3)).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu 3)))
    _ = _ := by unfold rate; ring
  have weighted : step*p*b < n*b := calc
    _ ≤ step*((x/b+gap)*b) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp₂)
    _ = step*(x/b*b)+step*gap*b := by ring
    _ ≤ rate*n+step*gap*b := Nat.add_le_add_right
      ((Nat.mul_le_mul_left step (Nat.div_mul_le_self x b)).trans positional) _
    _ < rate*n+(b-rate)*n := Nat.add_lt_add_left debt _
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le fits, Nat.mul_comm]
  obtain ⟨q,hq,hql,hqu⟩ := witness_of_primeWindow (x := x) hp localWindow
    ((Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm p a] using pla))
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [Nat.mul_comm p b] using pua))
    (Nat.lt_of_mul_lt_mul_right weighted)
  exact ⟨p,q,hp,hq,hql,hqu⟩

/-- The original two prime windows already cover a further 563,040 values. -/
theorem through549756376928 {n : ℕ} (hn : 2 ≤ n) (hi : n ≤ 549756376928) : HoldsAt n := by
  by_cases covered : n ≤ 549755813888
  · exact through549755813888 hn covered
  exact of_local_window_upper_width (lo:=549755813888) frontierLowWindow11 frontierWindow13
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hn (by omega) hi

#print axioms through549756376928

end OppermannP2.InitialCertificate
