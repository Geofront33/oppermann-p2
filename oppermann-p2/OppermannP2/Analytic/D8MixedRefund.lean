import OppermannP2.Analytic.D8SameBitMultiplicity

/-! Combine same-bit events with different-bit pairs in the original D8 refund. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real SievePointwise
open scoped Classical

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 220000

private def bitPrimes (p : ℕ) := (Ico (2^p) (2*2^p)).filter Nat.Prime

private def event (p m : ℕ) : Prop := SieveMass.Rough ((2:ℕ)^p : ℕ) m ∧
  2 ≤ ((bitPrimes p).filter (· ∣ m)).card

private def charge (J Y : ℝ) (p : ℕ) : ℝ := max 0 (J-Y-8*(p+1))

private theorem event_witness {m p : ℕ} (hm : 1 < m) (ev : event p m) :
    Nat.log 2 m.minFac = p ∧ ∃ q ∈ m.primeFactors.erase m.minFac, Nat.log 2 q = p := by
  have get k (h : k ∈ (bitPrimes p).filter (· ∣ m)) :
      (2:ℕ)^p ≤ k ∧ k < 2*2^p ∧ k.Prime ∧ k∣m := by
    obtain ⟨inBit,kd⟩ := mem_filter.mp h
    obtain ⟨inside,kp⟩ := mem_filter.mp inBit
    exact ⟨(mem_Ico.mp inside).1,(mem_Ico.mp inside).2,kp,kd⟩
  have ⟨q,hq⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ev.2)
  have mp := Nat.minFac_prime (by omega : m ≠ 1)
  have ml : (2:ℕ)^p ≤ m.minFac := by exact_mod_cast ev.1 _ mp (Nat.minFac_dvd _)
  have mu := (Nat.minFac_le_of_dvd (get q hq).2.2.1.two_le (get q hq).2.2.2).trans_lt (get q hq).2.1
  have mlog := Nat.log_eq_of_pow_le_of_lt_pow ml (by simpa [pow_succ,mul_comm] using mu)
  refine ⟨mlog,?_⟩
  obtain ⟨r,hr,distinct⟩ := exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 2) ev.2) m.minFac
  obtain ⟨rl,ru,rp,rd⟩ := get r hr
  refine ⟨r,mem_erase.mpr ⟨distinct,rp.mem_primeFactors rd (by omega)⟩,?_⟩
  exact Nat.log_eq_of_pow_le_of_lt_pow rl (by simpa [pow_succ,mul_comm] using ru)

private theorem charge_le {m q p : ℕ} (ml : Nat.log 2 m.minFac = p) (ql : Nat.log 2 q = p)
    (qp : 0 < q) (J Y : ℝ) : charge J Y p ≤ max 0 (J-Y-(score m.minFac+score q)) := by
  have mlt : m.minFac < 2^(p+1) := by rw [←ml]; exact Nat.lt_pow_succ_log_self (by decide) _
  have qlt : q < 2^(p+1) := by rw [←ql]; exact Nat.lt_pow_succ_log_self (by decide) _
  have s1 := (score_lt_iff_pow_lt (v:=4*(p+1)) (Nat.minFac_pos m)).mpr (by
    rw [show 4*(p+1)=(p+1)*4 by omega,pow_mul]
    exact Nat.pow_lt_pow_left mlt (by decide))
  have s2 := (score_lt_iff_pow_lt (v:=4*(p+1)) qp).mpr (by
    rw [show 4*(p+1)=(p+1)*4 by omega,pow_mul]
    exact Nat.pow_lt_pow_left qlt (by decide))
  unfold charge
  push_cast at s1 s2
  exact max_le_max_left _ (by linarith)

private theorem event_le_sum {m : ℕ} (hm : 1 < m) (I : Finset ℕ) (R : Finset (ℕ×ℕ))
    (valid : ∀ r∈R, r.1 = m.minFac ∧ r.2 ∈ m.primeFactors.erase m.minFac ∧
      Nat.log 2 r.1 ≠ Nat.log 2 r.2) (J Y : ℝ) :
    (∑ r∈R, max 0 (J-Y-(score r.1+score r.2))) +
      (∑ p∈I, if event p m then charge J Y p else 0) ≤ refund J Y m := by
  let S := R.image Prod.snd
  let g q := max 0 (J-Y-(score m.minFac+score q))
  let P := m.primeFactors.erase m.minFac
  have inj : Set.InjOn Prod.snd (R : Set (ℕ×ℕ)) := by
    intro r hr u hu eq
    exact Prod.ext ((valid r hr).1.trans (valid u hu).1.symm) eq
  have reform : (∑ r∈R, max 0 (J-Y-(score r.1+score r.2))) = ∑ q∈S, g q := by
    unfold S
    rw [sum_image inj]
    exact sum_congr rfl (fun r hr => by simp only [g,(valid r hr).1])
  have sub : S ⊆ P := fun _ h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact (valid r hr).2.1
  rw [reform,refund_eq_prime_sum hm]
  let i := Nat.log 2 m.minFac
  have eventSum : (∑ p∈I, if event p m then charge J Y p else 0) =
      if i∈I ∧ event i m then charge J Y i else 0 := by
    rw [show (∑ p∈I, if event p m then charge J Y p else 0) =
        ∑ p∈I, if p=i then (if event p m then charge J Y p else 0) else 0 from by
      apply sum_congr rfl
      intro p hp
      by_cases eq : p=i
      · rw [ite_eq_left eq]
      · rw [ite_eq_right eq,ite_eq_right (fun ev => eq (event_witness hm ev).1.symm)]]
    rw [sum_ite_eq']
    by_cases hI : i∈I <;> simp [hI]
  rw [eventSum]
  by_cases ev : i∈I ∧ event i m
  · rw [ite_eq_left ev]
    obtain ⟨q,hq,ql⟩ := (event_witness hm ev.2).2
    have qp : 0 < q := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos
    have outside : q∉S := by
      intro h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      exact (valid r hr).2.2 ((congrArg (Nat.log 2) (valid r hr).1).trans ql.symm)
    have together : insert q S ⊆ P := insert_subset hq sub
    calc
      _ ≤ (∑ k∈S, g k)+g q := add_le_add le_rfl (charge_le rfl ql qp J Y)
      _ = ∑ k∈insert q S, g k := by rw [sum_insert outside,add_comm]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg together (fun _ _ _ => le_max_left _ _)
  · rw [ite_eq_right ev,add_zero]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left _ _)

/-- Different-bit pairs and same-bit events use disjoint prime factors of
one and the same D8 refund. Repeated minimum prime factors may contribute to
same-bit events. -/
theorem mixed_refund {n A : ℕ} (hA : 1 ≤ A) (Z J Y : ℝ)
    (I : Finset ℕ) (cut : ∀ p∈I, Z ≤ ((2:ℕ)^p:ℕ))
    (R : Finset (ℕ×ℕ)) (off : ∀ r∈R, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧
      Z ≤ (r.1:ℝ) ∧ Nat.log 2 r.1 ≠ Nat.log 2 r.2) :
    (∑ r∈R, SieveMass.pairRefundMass n A J Y r) +
      (∑ p∈I, ∑ m∈SieveMass.halfInterval n A,
        if event p m then halfTent n A m*charge J Y p else 0) ≤
      ∑ m∈halfSupport n A Z, halfTent n A m*refund J Y m := by
  rw [SieveMass.halfSupport_eq,sum_filter]
  unfold SieveMass.pairRefundMass SieveMass.cofactorMass
  simp_rw [mul_sum]
  rw [sum_comm (s:=R),sum_comm (s:=I),←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hm1 : 1 < m := hA.trans_lt (mem_Ioo.mp hm).1
  let ok (r : ℕ×ℕ) := SieveMass.Survives ((r.1:ℝ)+1) (r.1*r.2) m
  let P := R.filter ok
  have Pgood r (hr : r∈P) : r.1 = m.minFac ∧ r.2 ∈ m.primeFactors.erase m.minFac ∧
      Nat.log 2 r.1 ≠ Nat.log 2 r.2 := by
    obtain ⟨hrR,hrOk⟩ := mem_filter.mp hr
    obtain ⟨pa,pb,order,z,sep⟩ := off r hrR
    have first := (pair_forces_least pa pb order hrOk.1 (fun q qp div => by
      have ge := hrOk.2 q qp div
      exact_mod_cast (show (r.1:ℝ)<q by linarith))).1.symm
    refine ⟨first,mem_erase.mpr ⟨?_,pb.mem_primeFactors ((dvd_mul_left _ _).trans hrOk.1) (by omega)⟩,sep⟩
    rw [←first]
    exact order.ne'
  have off_eq : (∑ r∈R, max 0 (J-Y-(score r.1+score r.2)) *
      (if ok r then halfTent n A m else 0)) =
      halfTent n A m * ∑ r∈P, max 0 (J-Y-(score r.1+score r.2)) := by
    rw [mul_sum,show P = R.filter ok from rfl,sum_filter]
    apply sum_congr rfl
    intro r hr
    split_ifs <;> ring
  have on_eq : (∑ p∈I, if event p m then halfTent n A m*charge J Y p else 0) =
      halfTent n A m * (∑ p∈I, if event p m then charge J Y p else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => by split_ifs <;> simp
  change _ + _ ≤ _
  rw [off_eq,on_eq,←mul_add]
  by_cases rough : SieveMass.Rough Z m
  · rw [ite_eq_left rough]
    exact mul_le_mul_of_nonneg_left (event_le_sum hm1 I P Pgood J Y) (le_max_left _ _)
  · rw [ite_eq_right rough]
    have empty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hR := (mem_filter.mp hr).1
      apply rough
      intro q qp div
      refine (off r hR).2.2.2.1.trans ?_
      rw [(Pgood r hr).1]
      exact_mod_cast Nat.minFac_le_of_dvd qp.two_le div
    have zero : (∑ p∈I, if event p m then charge J Y p else 0) = 0 := by
      apply sum_eq_zero
      intro p hp
      exact ite_eq_right (fun ev => rough (fun q qp div => (cut p hp).trans (ev.1 q qp div)))
    simp [empty,zero]

#print axioms mixed_refund

end
end OppermannP2.D8SameBitTriples
