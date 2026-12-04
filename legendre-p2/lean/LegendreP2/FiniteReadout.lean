module

public import LegendreP2.FiniteGroups
public import LegendreP2.Richert

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset BlockSieve FiniteTriangle

/-- Actual weight on multiples among the rough integers used by Richert's criterion. -/
noncomputable def roughMultiples (n z d : ℕ) :=
  ∑ m ∈ Richert.rough n z, if d∣m then g n m else 0

private theorem factor_rough {z m : ℕ} (hm : m≠0) :
    Rough z.primesBelow m ↔ ∀ p∈m.primeFactors, (z:ℝ)≤p := by
  constructor
  · intro h p hp
    apply Nat.cast_le.mpr
    by_contra! lt
    exact h p (Nat.mem_primesBelow.mpr ⟨lt,Nat.prime_of_mem_primeFactors hp⟩)
      (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hd
    obtain ⟨lt,prime⟩ := Nat.mem_primesBelow.mp hp
    exact lt.not_ge (Nat.cast_le.mp (h p (Nat.mem_primeFactors.mpr ⟨prime,hd,hm⟩)))

theorem mass_eq_roughMultiples (n z d : ℕ) :
    mass n d z.primesBelow = (d:ℝ)/H n * roughMultiples n z d := by
  classical
  unfold mass JointMass.multiples roughMultiples Richert.rough
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m≠0 := Nat.ne_zero_of_lt (Finset.mem_Ioo.mp hm).1
  simp only [oldWeight,factor_rough hm']
  split_ifs <;> rfl

theorem base_readout {Q n top z : ℕ} {t : Table} (h : Sound Q n top z.primesBelow t) :
    -(t.neg 0:ℝ) ≤ (Q:ℝ)/H n * ∑ m ∈ Richert.rough n z, g n m := by
  have b := h 1 0 (by decide) (Nat.zero_le _) (by decide)
    (fun p _ => Nat.coprime_one_left p) false
  rw [mass_eq_roughMultiples] at b
  simp [sign,Table.atSign,roughMultiples] at b
  calc
    _ ≤ -(-((Q:ℝ)*((H n)⁻¹* ∑ m ∈ Richert.rough n z, g n m))) := neg_le_neg b
    _ = _ := by ring

theorem prime_readout {Q n top z p s : ℕ} {t : Table} (h : Sound Q n top z.primesBelow t)
    (prime : p.Prime) (hz : z≤p) (hs : s≤top) (score : p^128≤2^s) :
    (Q:ℝ)/H n * roughMultiples n z p ≤ (t.pos s:ℝ)/p := by
  have cop (q : ℕ) (hq : q∈z.primesBelow) : p.Coprime q := by
    obtain ⟨lt,qp⟩ := Nat.mem_primesBelow.mp hq
    exact (Nat.coprime_primes prime qp).mpr (by omega)
  have b := h p s prime.pos hs score cop true
  rw [mass_eq_roughMultiples] at b
  simp only [sign,ite_true,mul_one,Table.atSign] at b
  rw [le_div_iff₀ (by exact_mod_cast prime.pos)]
  calc
    _ = (Q:ℝ)*((p:ℝ)/H n*roughMultiples n z p) := by ring
    _ ≤ _ := b

/-- The same mark sum appears whether it is taken over integers in the square
or first over prime divisors in the sieve. The cutoff is real and strict. -/
theorem marked_sum (n z : ℕ) (y : ℝ) (hy : 1<y) :
    (∑ m ∈ Richert.rough n z, g n m*Richert.charges y m) =
      ∑ p ∈ (Nat.primesBelow ⌈y⌉₊).filter (z≤·),
        Richert.unitCharge y p * roughMultiples n z p := by
  classical
  simp only [roughMultiples,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have hmI := Finset.mem_filter.mp hm
  have nz : m≠0 := Nat.ne_zero_of_lt (Finset.mem_Ioo.mp hmI.1).1
  have rough : ∀ p∈m.primeFactors, (z:ℝ)≤p := hmI.2
  rw [Richert.charges,Finset.mul_sum]
  let support := (Nat.primesBelow ⌈y⌉₊).filter (z≤·)
  have restrict' : (m.primeFactors.filter fun p : ℕ => (p:ℝ)<y) = support.filter (fun p => p∣m) := by
    ext p
    simp only [Finset.mem_filter,support,Nat.mem_primesBelow,Nat.lt_ceil,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨pp,hd,_⟩,lt⟩
      exact ⟨⟨⟨lt,pp⟩,Nat.cast_le.mp (rough p (Nat.mem_primeFactors.mpr ⟨pp,hd,nz⟩))⟩,hd⟩
    · rintro ⟨⟨⟨lt,pp⟩,_⟩,hd⟩
      exact ⟨⟨pp,hd,nz⟩,lt⟩
  have zeroCharge (p : ℕ) (gt : ¬ (p:ℝ)<y) : Richert.unitCharge y p=0 := by
    have hlog := Real.log_le_log (by positivity : 0<y) (le_of_not_gt gt)
    have hratio : 1 ≤ Real.log p/Real.log y := (one_le_div (Real.log_pos hy)).mpr hlog
    exact max_eq_left (by linarith)
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ)<y), g n m*Richert.unitCharge y p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with lt
      · rfl
      · simp [zeroCharge p lt]
    _ = _ := by
      rw [restrict',Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hd : p∣m <;> simp [hd,mul_comm]
end LegendreP2.FiniteSieve
