import OppermannP2.HalfJointChannels
import OppermannP2.HalfJointMarks
import LegendreP2.BuchstabTwoCutPhysical
import LegendreP2.JointMediumGeometry

/-! Read a joint channel as the deduction of a marked prime. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.Joint LegendreP2.FiniteSieve
open LegendreP2.BlockSieve (Rough)
open LegendreP2.Joint.Direct25 (Channels amount)
open Cutpoints (edge)
open Greaves (score)
open HalfGreaves (peakWeight peak_nonneg weightedMultiples)
open HalfGreaves.Recurrence (hardWeight multiples)
open SievePointwise (halfSupport)
open SieveMass (halfInterval)
open scoped Classical

noncomputable section

private theorem rough_support (n left z : ℕ) :
    halfSupport n left z = (halfInterval n left).filter (Rough z.primesBelow) := by
  classical
  ext m
  rw [SievePointwise.mem_halfSupport,mem_filter,halfInterval,mem_Ioo]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q hq divides
    obtain ⟨less,prime⟩ := Nat.mem_primesBelow.mp hq
    exact (not_lt_of_ge (Nat.cast_le.mp (h q prime divides))) less
  · intro h q prime divides
    apply Nat.cast_le.mpr
    by_contra! less
    exact h q (Nat.mem_primesBelow.mpr ⟨less,prime⟩) divides

/-- A normalized channel upper bound gives the physical prime charge used for binning. -/
theorem fee_of_half_state {Q n left p z Y : ℕ} {B : Finset ℕ} {w : ℕ→ℝ}
    {J k v residual cap : ℝ} (zpos : 0 < z)
    (rough : J-2*Y ≤ score z) (pk : k ≤ score p) (ky : k ≤ Y)
    (room : 2*v ≤ J-Y) (param : (Y:ℝ)-k ≤ residual)
    (members : ∀ q ∈ B, q.Prime ∧ q<p ∧ score q<v ∧ score q-(J-2*Y) ≤ w q)
    (state : signed Q n left p (jointWeight n left z.primesBelow B w residual) true ≤ cap) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n left p z J Y/Y ≤ cap/Y := by
  classical
  have cmp : localFee n left p z J Y ≤
      multiples (halfInterval n left) p (jointWeight n left z.primesBelow B w residual) := by
    unfold localFee weightedMultiples multiples
    simp only [rough_support,sum_filter]
    apply sum_le_sum
    intro m hm
    by_cases dp : p∣m
    · by_cases ok : Rough z.primesBelow m
      · have mn := Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
        have rr (q : ℕ) (hq : q∈m.primeFactors) : J-2*Y ≤ score q := by
          have prime := Nat.prime_of_mem_primeFactors hq
          have zle : z ≤ q := le_of_not_gt (fun lt =>
            ok q (Nat.mem_primesBelow.mpr ⟨lt,prime⟩) (Nat.dvd_of_mem_primeFactors hq))
          exact rough.trans (Greaves.score_mono (Nat.cast_pos.mpr zpos) (Nat.cast_le.mpr zle))
        have deduct := mark_le_actual (m:=m) (B:=B) (fun q=>score q) w rr pk ky
          (fun q hq => by
            obtain ⟨mem,dvd⟩ := mem_filter.mp hq
            obtain ⟨prime,lt,sv,wt⟩ := members q mem
            exact ⟨prime.mem_primeFactors dvd mn,lt,sv,wt⟩) room
        have mono : actual B w m (Y-k) ≤ actual B w m residual := by
          change (if (hits B m).card=0 then 1 else 0)*(Y-k)+_ ≤
            (if (hits B m).card=0 then 1 else 0)*residual+_
          have nn : 0 ≤ (if (hits B m).card=0 then 1 else 0 : ℝ) := by split <;> norm_num
          exact add_le_add (mul_le_mul_of_nonneg_left param nn) le_rfl
        simpa only [ite_eq_left dp,ite_eq_left ok,jointWeight,hardWeight] using
          mul_le_mul_of_nonneg_left (deduct.trans mono) (peak_nonneg n left m)
      · simp [dp,ok,jointWeight,hardWeight]
    · simp [dp]
  have sc : 0 ≤ (Q:ℝ)*((p:ℝ)/width n) := by unfold width; positivity
  have phys := mul_le_mul_of_nonneg_left cmp sc
  unfold signed at state
  simp only [sign,ite_true,one_mul] at state
  calc
    _ = ((Q:ℝ)*((p:ℝ)/width n)*localFee n left p z J Y)/Y := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (phys.trans state) (Nat.cast_nonneg _)

/-- The stored root address is one past the lower fractional prime score. -/
theorem fee_at_root {Q n left p z Y J top last level f : ℕ} {B : Finset ℕ} {w : ℕ→ℝ}
    {t : Channels} (zpos : 0<z) (ypos : 0<Y) (prime : p.Prime) (large : z ≤ p)
    (lastPrime : (p:ℝ)<edge Y) (lev : level ≤ smallScore p)
    (limit : smallScore p+1 ≤ top) (space : 2*level+Y ≤ J)
    (rough : (J:ℝ)-2*Y ≤ score z)
    (members : ∀ q ∈ B, q.Prime ∧ q<p ∧ score q<level ∧ score q-((J:ℝ)-2*Y) ≤ w q)
    (bounds : ChannelBounds Q n left top last Y ((2:ℤ)*Y-J) z.primesBelow B w level t)
    (read : t 0 (smallScore p+1) true ≤ f) :
    (p:ℝ)*((Q:ℝ)/width n)*localFee n left p z J Y/Y ≤ f := by
  let k := smallScore p
  have kt : k<Y := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  have ek : edge k ≤ p :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have kp := (Packed.in_bucket_score (Packed.bucket_mem.mpr
    ⟨prime,ek,(BuchstabTwoCut.score_lt_edge prime).mp (Nat.lt_succ_self k)⟩)).1
  have cop (q : ℕ) (hq : q∈z.primesBelow∪B) : p.Coprime q := by
    rcases mem_union.mp hq with small|mid
    · obtain ⟨lt,qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (lt.trans_le large))
    · exact (Nat.coprime_primes prime (members q mid).1).mpr (ne_of_gt (members q mid).2.1)
  have value := bounds p (k+1) 0 prime.pos limit (Nat.zero_le _)
    (by simpa using lev.trans (Nat.le_succ k)) (Nat.lt_log2_self.le) cop true (by decide)
  have shift : amount Y ((2:ℤ)*Y-J) 0 (k+1)=(Y:ℤ)-k := by simp [amount]
  rw [shift] at value
  have raw : signed Q n left p (jointWeight n left z.primesBelow B w ((Y:ℝ)-k)) true ≤ (Y:ℝ)*f := by
    push_cast at value
    exact value.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast read) (Nat.cast_nonneg _))
  have room : 2*(level:ℝ) ≤ J-Y := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast space
  have bill := fee_of_half_state zpos rough kp (by exact_mod_cast kt.le)
    room le_rfl members raw
  exact bill.trans_eq (mul_div_cancel_left₀ (f:ℝ) (by exact_mod_cast ypos.ne'))

#print axioms fee_of_half_state
#print axioms fee_at_root

end

end OppermannP2.HalfJoint
