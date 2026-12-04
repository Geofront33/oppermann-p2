module

public import LegendreP2.JointLinear
public import LegendreP2.JointWindow

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve FiniteTriangle BlockSieve
noncomputable section

/-- Translate the zero/one-hit state into the actual deduction for a prime
dividing an integer in the square window. The stored affine parameter may
be any upper bound, including the displaced grid parameter. -/
theorem fee_of_joint_bound {Q n p z Y : ℕ} {B : Finset ℕ} {w : ℕ→ℝ}
    {J k v : ℝ} {a cap : ℤ} (zpos : 0<z) (ypos : 0<Y)
    (rough : J-2*Y≤Greaves.score z) (pk : k≤Greaves.score p) (ky : k≤Y)
    (room : 2*v≤J-Y) (param : (Y:ℝ)-k≤a)
    (members : ∀q∈B,q.Prime ∧ q<p ∧ Greaves.score q<v ∧ Greaves.score q-(J-2*Y)≤w q)
    (state : jointMass Q n p z.primesBelow B w a≤cap) :
    (p:ℝ)*((Q:ℝ)/H n)*localFee n z p J Y/Y ≤ Elementary.up cap.toNat Y := by
  classical
  have cmp : localFee n z p J Y≤JointMass.multiples n p (weighted z.primesBelow B w n a) := by
    unfold localFee weighted JointMass.multiples
    apply sum_le_sum
    intro m hm
    by_cases dp : p∣m
    · simp only [if_pos dp]
      by_cases ok : Rough z.primesBelow m
      · have mn := Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
        have rr (q : ℕ) (hq : q∈m.primeFactors) : J-2*Y≤Greaves.score q := by
          have prime:=Nat.prime_of_mem_primeFactors hq
          have zle : z≤q := le_of_not_gt (fun lt=>ok q (Nat.mem_primesBelow.mpr ⟨lt,prime⟩) (Nat.dvd_of_mem_primeFactors hq))
          exact rough.trans (Greaves.score_mono (Nat.cast_pos.mpr zpos) (Nat.cast_le.mpr zle))
        have marked := mark_le_actual (m:=m) (B:=B) (fun q=>Greaves.score q) w rr pk ky
          (fun q hq=>by
            obtain ⟨mem,dvd⟩ := mem_filter.mp hq
            obtain ⟨prime,lt,sv,wt⟩:=members q mem
            exact ⟨prime.mem_primeFactors dvd mn,lt,sv,wt⟩) room
        have mono : actual B w m (Y-k)≤actual B w m a := by
          change (if (hits B m).card=0 then 1 else 0)*(Y-k)+_ ≤ (if (hits B m).card=0 then 1 else 0)*(a:ℝ)+_
          have nn : 0≤(if (hits B m).card=0 then 1 else 0 : ℝ) := by split <;> norm_num
          exact add_le_add (mul_le_mul_of_nonneg_left param nn) le_rfl
        rw [oldWeight,if_pos ok]
        exact mul_le_mul_of_nonneg_left (marked.trans mono)
          (div_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (radius_pos n).le)
      · simp [oldWeight,ok]
    · simp [dp]
  have sc : 0≤(Q:ℝ)*((p:ℝ)/H n) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by unfold H;positivity))
  have phys := mul_le_mul_of_nonneg_left cmp sc
  unfold jointMass signedMass at state
  simp only [sign,if_true,one_mul] at state
  have rounded := up_real cap.toNat Y ypos
  have trim : (cap:ℝ)≤cap.toNat := by exact_mod_cast Int.self_le_toNat cap
  calc
    _ = ((Q:ℝ)*((p:ℝ)/H n)*localFee n z p J Y)/Y := by ring
    _ ≤ (cap:ℝ)/Y := div_le_div_of_nonneg_right (phys.trans state) (Nat.cast_nonneg _)
    _ ≤ (cap.toNat:ℝ)/Y := div_le_div_of_nonneg_right trim (Nat.cast_nonneg _)
    _ ≤ _ := rounded

end
end LegendreP2.Joint
