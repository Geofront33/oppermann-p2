module

public import LegendreP2.GreavesPacket

@[expose] public section

namespace LegendreP2.Greaves
open Finset FiniteSieve FiniteTriangle BlockSieve Cutpoints
noncomputable section

def fee (n z p : ℕ) (V Y : ℝ) := JointMass.multiples n p
  (fun m => oldWeight n z.primesBelow m * charge m.primeFactors (fun q=>score q) V Y p)

private theorem rough_iff {m z : ℕ} (mn : m≠0) :
    Rough z.primesBelow m ↔ ∀q∈m.primeFactors,(z:ℝ)≤q := by
  constructor
  · intro h q hq
    apply Nat.cast_le.mpr
    by_contra! lt
    exact h q (Nat.mem_primesBelow.mpr ⟨lt,Nat.prime_of_mem_primeFactors hq⟩) (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq d
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hq
    exact lt.not_ge (Nat.cast_le.mp (h q (pr.mem_primeFactors d mn)))

private theorem lt_edge {p : ℕ} (pp : p.Prime) (Y : ℝ) :
    score p<Y ↔ (p:ℝ)<edge Y := by
  unfold score edge
  rw [←Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast pp.pos)]
  constructor <;> intro ht <;> linarith

/-- Swap the actual divisor deductions and the marked prime sum, preserving
the strict real upper endpoint and all divisibility conditions. -/
theorem sum_fee (n z : ℕ) (V Y : ℝ) :
    (∑ m∈Richert.rough n z,g n m*deductions V Y m) =
      ∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (z≤·),fee n z p V Y := by
  classical
  simp only [fee,JointMass.multiples]
  rw [sum_comm]
  unfold Richert.rough
  rw [sum_filter]
  apply sum_congr rfl
  intro m hm
  have nz := Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
  have equivalent := rough_iff (z:=z) nz
  by_cases rough : ∀q∈m.primeFactors,(z:ℝ)≤q
  · have hr := equivalent.mpr rough
    simp only [if_pos rough,oldWeight,if_pos hr,deductions,mul_sum]
    let S := (Nat.primesBelow ⌈edge Y⌉₊).filter (z≤·)
    have restrict : m.primeFactors.filter (fun p : ℕ=>score p<Y) = S.filter (·∣m) := by
      ext p
      simp only [S,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨pp,hp,_⟩,lt⟩
        exact ⟨⟨⟨(lt_edge pp _).mp lt,pp⟩,Nat.cast_le.mp (rough p (pp.mem_primeFactors hp nz))⟩,hp⟩
      · rintro ⟨⟨⟨lt,pp⟩,_⟩,hp⟩
        exact ⟨⟨pp,hp,nz⟩,(lt_edge pp _).mpr lt⟩
    calc
      _ = ∑ p∈m.primeFactors.filter (fun p : ℕ=>score p<Y),
        g n m * charge m.primeFactors (fun q=>score q) V Y p := by
          rw [sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases lt : score p<Y <;> simp [lt,charge]
      _ = _ := by rw [restrict,sum_filter]
  · have hr := equivalent.not.mpr rough
    simp only [if_neg rough,oldWeight,if_neg hr,zero_mul,ite_self,sum_const_zero]

/-- From the actual weighted table for a completed packet to its cell ceiling
in C++ (the subsequent minimum can also use an upper bound from the least
prime integral). The hypotheses describe the actual block rates and scores. -/
theorem fee_packet {Q n z top k Y p : ℕ} {P B : Finset ℕ} {a v : ℕ→ℝ} {V c : ℝ} {tb : Table}
    (table : WeightedSound Q n top P (fun m=>oldWeight n z.primesBelow m*packetFactor B a m) tb)
    (pp : p.Prime) (cop : ∀q∈P,p.Coprime q) (sc : p^128≤2^(k+1)) (stop : k+1≤top)
    (rz : 0<z) (rough : V≤score z) (lo : (k:ℝ)≤score p) (hi : score p≤c) (cy : c<Y)
    (prime : ∀q∈B,q.Prime) (lt : ∀q∈B,q<p) (height : ∀q∈B,score q≤v q)
    (rate : ∀q∈B,a q=alpha V Y c (v q)) :
    (p:ℝ)*(Q/H n)*fee n z p V Y/Y ≤ Elementary.up ((Y-k)*cap tb (k+1)) Y := by
  have hY : 0<Y := by have kr := Nat.cast_nonneg (α:=ℝ) k; exact_mod_cast (by linarith : (0:ℝ)<Y)
  have ky : k≤Y := by exact_mod_cast lo.trans (hi.trans cy.le)
  have hq : 0≤(Q:ℝ)/H n := div_nonneg (Nat.cast_nonneg _) (by unfold H; positivity)
  let wt := fun m => oldWeight n z.primesBelow m * packetFactor B a m
  have cmp : fee n z p V Y ≤ ((Y:ℝ)-k)*JointMass.multiples n p wt := by
    rw [fee,JointMass.multiples,JointMass.multiples,mul_sum]
    apply sum_le_sum
    intro m hm
    have nz := Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
    by_cases div : p∣m
    · simp only [if_pos div,wt]
      by_cases h : Rough z.primesBelow m
      · have rr := (rough_iff nz).mp h
        have fac := packet_charge (p:=p) nz
          (fun q hq => rough.trans (score_mono (by exact_mod_cast rz) (rr q hq)))
          lo hi cy prime lt v height rate
        simp only [oldWeight,if_pos h]
        have zp : 0≤g n m := div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (radius_pos _).le
        linarith only [mul_le_mul_of_nonneg_left fac zp]
      · simp [oldWeight,h]
    · simp [div]
  have hz := table p (k+1) pp.pos stop sc cop true
  change (Q:ℝ)*1*((p:ℝ)/H n*JointMass.multiples n p wt) ≤ (tb.pos (k+1):ℝ) at hz
  have co : (tb.pos (k+1):ℝ)≤cap tb (k+1) := by exact_mod_cast Int.self_le_toNat (tb.pos (k+1))
  have bound := mul_le_mul_of_nonneg_left (hz.trans co) (sub_nonneg.mpr (Nat.cast_le.mpr ky : (k:ℝ)≤Y))
  have physical := mul_le_mul_of_nonneg_left cmp (mul_nonneg (Nat.cast_nonneg p) hq)
  have cc := up_real ((Y-k)*cap tb (k+1)) Y hY
  push_cast only [Nat.cast_mul,Nat.cast_sub ky] at cc
  apply le_trans _ cc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ _ := physical
    _ = ((Y:ℝ)-k)*((Q:ℝ)*1*((p:ℝ)/H n*JointMass.multiples n p wt)) := by ring
    _ ≤ _ := bound

end
end LegendreP2.Greaves
