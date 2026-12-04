module

public import LegendreP2.JointMarks
public import LegendreP2.GreavesFee

@[expose] public section

namespace LegendreP2.Joint
open Finset Real FiniteTriangle FiniteSieve BlockSieve Cutpoints
open Greaves (score score_mono)
noncomputable section
open scoped Classical

def marked (J Y : ℝ) (m : ℕ) := ∑ p∈m.primeFactors, mark m.primeFactors (fun q=>score q) J Y p

theorem squarefree_marks {m : ℕ} (hs : Squarefree m) {J Y : ℝ} (hy : 0≤Y)
    (ct : 3≤m.primeFactorsList.length) (limit : score m≤J)
    (rough : ∀ q∈m.primeFactors,J-2*Y≤score q) : 3*Y-J≤marked J Y m := by
  have hc : m.primeFactors.card=m.primeFactorsList.length := by
    exact List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  apply mark_threshold (hc ▸ ct) hy _ rough
  · unfold score
    rw [←mul_sum,←Real.logb_prod m.primeFactors (fun p : ℕ => (p:ℝ))]
    · rw [←prod_natCast m.primeFactors (fun p : ℕ => p),Nat.prod_primeFactors_of_squarefree hs]
      exact limit
    · intro p hp;exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  · intro a ha b _ ab
    exact score_mono (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos) (by exact_mod_cast ab)

private theorem tent_bounds (n m : ℕ) : 0≤g n m ∧ g n m≤2 := by
  rw [g_eq_manuscript]
  have v : 0≤2*|(m:ℝ)-center n|/H n := by unfold H; positivity
  constructor
  · positivity
  · have h := max_le (by norm_num : (0:ℝ) ≤ 1) (show 1-2*|(m:ℝ)-center n|/H n ≤ 1 by linarith)
    linarith

/-- The zero-or-one retained mark forces an almost prime once its weighted margin is positive. -/
theorem inSquare_of_marks {n : ℕ} {z J Y : ℝ} (hn : 1≤n) (hz : 1<z)
    (hy : 0≤Y) (hl : 0≤3*Y-J) (hv : J-2*Y≤score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (net : (3*Y-J)*2*(2*(n:ℝ)/(z-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) <
      (3*Y-J)*(∑ m∈Richert.rough n z,g n m) -
        ∑ m∈Richert.rough n z,g n m*marked J Y m) : InSquare n := by
  classical
  let S := Richert.rough n z
  let bad := S.filter (fun m => ¬Squarefree m)
  have inside {m : ℕ} (hm : m∈S) : n^2<m ∧ m<(n+1)^2 := mem_Ioo.mp (mem_filter.mp hm).1
  have rr {m : ℕ} (hm : m∈S) {p : ℕ} (hp : p∈m.primeFactors) : J-2*Y≤score p :=
    hv.trans (score_mono (by linarith) ((mem_filter.mp hm).2 p hp))
  have count := SquareLoss.rough_nonsquarefree_card hz bad
    (fun _ hm => inside (mem_filter.mp hm).1) (by
      intro m hm p pp pd
      have hi := (mem_filter.mp hm).1
      exact (mem_filter.mp hi).2 p (pp.mem_primeFactors pd (Nat.ne_zero_of_lt (inside hi).1)))
    (fun _ h => (mem_filter.mp h).2)
  apply inSquare_of_mass S (fun m => (3*Y-J)*g n m - g n m*marked J Y m)
    (fun m => if ¬Squarefree m then (3*Y-J)*2 else 0) (fun _ h => inside h) _ _ hn
  · intro m hm hm3
    by_cases sf : Squarefree m
    · rw [if_neg (not_not.mpr sf)]
      have hh : m≤n^2+2*n := by have := (inside hm).2; nlinarith
      have pos := Nat.zero_lt_of_lt (inside hm).1
      have paid := squarefree_marks sf hy hm3
        ((score_mono (by exact_mod_cast pos) (by exact_mod_cast hh)).trans height) (fun p hp => rr hm hp)
      linarith only [mul_le_mul_of_nonneg_left paid (tent_bounds n m).1]
    · rw [if_pos sf]
      have cp : 0 ≤ marked J Y m := sum_nonneg fun _ _ => mark_nonneg (fun _ h => rr hm h) _
      linarith only [mul_nonneg (tent_bounds n m).1 cp,mul_le_mul_of_nonneg_left (tent_bounds n m).2 hl]
  · rw [←sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,←mul_sum]
    apply lt_of_le_of_lt _ net
    have h := mul_le_mul_of_nonneg_right count (mul_nonneg hl (by norm_num : (0:ℝ)≤2))
    dsimp only [bad] at h
    linarith only [h]

def localFee (n z p : ℕ) (J Y : ℝ) := JointMass.multiples n p
  (fun m => oldWeight n z.primesBelow m * mark m.primeFactors (fun q=>score q) J Y p)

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
theorem sum_localFee (n z : ℕ) (J Y : ℝ) :
    (∑ m∈Richert.rough n z,g n m*marked J Y m) =
      ∑ p∈(Nat.primesBelow ⌈edge Y⌉₊).filter (z≤·),localFee n z p J Y := by
  classical
  simp only [localFee,JointMass.multiples]
  rw [sum_comm]
  unfold Richert.rough
  rw [sum_filter]
  apply sum_congr rfl
  intro m hm
  have nz := Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
  have equivalent := rough_iff (z:=z) nz
  by_cases rough : ∀q∈m.primeFactors,(z:ℝ)≤q
  · have hr := equivalent.mpr rough
    simp only [if_pos rough,oldWeight,if_pos hr,marked,mul_sum]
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
        g n m * mark m.primeFactors (fun q=>score q) J Y p := by
          rw [sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases lt : score p<Y
          · simp [lt]
          · simp [lt,mark,Greaves.charge]
      _ = _ := by rw [restrict,sum_filter]
  · have hr := equivalent.not.mpr rough
    simp only [if_neg rough,oldWeight,if_neg hr,zero_mul,ite_self,sum_const_zero]


end
end LegendreP2.Joint
