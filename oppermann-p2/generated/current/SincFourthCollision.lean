import SincFourthDiagonal
import OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

/-! The complete equal-frequency kernel is governed by the common
divisor of the two actual short moduli. -/

namespace OppermannP2.SincFourthDiagonal

open Finset
open PrefixFrequencyDiagonal (reduced_numerator_dvd)

/-- Summing over equal rational frequencies needs only the sinc⁴ price
at their common denominator, with no log of the frequency cutoff. -/
theorem equal_frequency_sum (F G : Finset ℕ) {a b : ℕ} (ap : 0 < a)
    {s : ℝ} (sp : 0 < s) :
    (∑ kl ∈ (F ×ˢ G).filter (fun kl => kl.1*b = kl.2*a), term (s*a) kl.1) ≤
      min ((s*(a.gcd b:ℝ))/3) (((s*(a.gcd b:ℝ))^4)/90) := by
  classical
  let g := a.gcd b
  let u := a/g
  let pairs := (F ×ˢ G).filter (fun kl => kl.1*b = kl.2*a)
  let read (kl : ℕ × ℕ) := kl.1/u
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b ap
  have up : 0 < u := Nat.div_pos (Nat.gcd_le_left b ap) gp
  have divides (kl : ℕ×ℕ) (h : kl ∈ pairs) : u ∣ kl.1 :=
    reduced_numerator_dvd ap (mem_filter.mp h).2
  have inject : Set.InjOn read (↑pairs : Set (ℕ×ℕ)) := by
    intro kl hk xy hx eq
    have first : kl.1 = xy.1 := by
      simpa only [read,Nat.div_mul_cancel (divides _ hk),Nat.div_mul_cancel (divides _ hx)] using
        congrArg (fun t : ℕ => t*u) eq
    refine Prod.ext first (Nat.mul_right_cancel ap ?_)
    rw [←(mem_filter.mp hk).2,←(mem_filter.mp hx).2,first]
  calc
    _ = ∑ j ∈ pairs.image read, term (s*g) j := by
      rw [sum_image inject]
      apply sum_congr rfl
      intro kl hk
      have A : (u:ℝ)*(g:ℝ) = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have K : (read kl:ℝ)*(u:ℝ) = kl.1 := by exact_mod_cast Nat.div_mul_cancel (divides _ hk)
      have frequency : Real.pi*(kl.1:ℝ)/(s*a) = Real.pi*(read kl:ℝ)/(s*g) := by
        rw [←A,←K]
        field_simp [sp.ne',Nat.cast_ne_zero.mpr gp.ne',Nat.cast_ne_zero.mpr up.ne']
      simp only [term,frequency]
    _ ≤ _ := sum_le_min (mul_pos sp (Nat.cast_pos.mpr gp)) _

#print axioms equal_frequency_sum

end OppermannP2.SincFourthDiagonal
