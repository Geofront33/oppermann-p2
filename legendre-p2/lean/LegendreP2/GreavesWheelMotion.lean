module

public import LegendreP2.GreavesWheelGeneral
public import LegendreP2.SimdWords

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
open FiniteSieve.SimdWords (radix digit)
set_option maxHeartbeats 450000

/-- Doubled-grid triangular mass and its forward difference in the radius. -/
def height (P : Finset ℤ) (c : ℤ) (a : ℕ) :=
  ∑k∈P,((a:ℤ)-|c-2*k|).toNat
def population (P : Finset ℤ) (c : ℤ) (a : ℕ) :=
  ∑k∈P,if |c-2*k|≤(a:ℤ) then 1 else (0:ℕ)
def hit (P : Finset ℤ) (x : ℤ) :=
  ∑k∈P,if x=2*k then 1 else (0:ℕ)

theorem height_corners (P : Finset ℤ) (c a : ℕ) :
    (height P c a:ℤ)=cornersAt P c a := by
  simp only [height,cornersAt,Nat.cast_sum]
  apply sum_congr rfl;intro k _;omega

theorem height_zero (P : Finset ℤ) (c : ℤ) : height P c 0=0 := by
  unfold height;apply sum_eq_zero;intro k _
  have nn:=abs_nonneg (c-2*k);omega

theorem population_zero (P : Finset ℤ) (c : ℤ) : population P c 0=hit P c := by
  unfold population hit
  apply sum_congr rfl;intro k _
  simp only [Nat.cast_zero,abs_nonpos_iff,sub_eq_zero]

theorem height_succ (P : Finset ℤ) (c : ℤ) (a : ℕ) :
    height P c (a+1)=height P c a+population P c a := by
  unfold height population
  rw [←sum_add_distrib];apply sum_congr rfl;intro k _
  split_ifs <;> omega

theorem population_succ (P : Finset ℤ) (c : ℤ) (a : ℕ) :
    population P c (a+1)=population P c a+hit P (c-(a+1))+hit P (c+(a+1)) := by
  unfold population hit
  rw [←sum_add_distrib,←sum_add_distrib];apply sum_congr rfl;intro k _
  simp only [abs_le,Nat.cast_add,Nat.cast_one]
  split_ifs <;> omega

theorem hit_le (P : Finset ℤ) (x : ℤ) : hit P x≤1 := by
  classical
  by_cases ex : ∃k∈P,x=2*k
  · obtain ⟨k,hp,h⟩:=ex
    rw [hit,sum_eq_single k]
    · split <;> decide
    · intro j _ neq
      rw [if_neg (by omega : x≠2*j)]
    · exact fun hn=>(hn hp).elim
  · have nh (k : ℤ) (hk : k∈P) : x≠2*k := fun e=>ex ⟨k,hk,e⟩
    simp [hit,sum_eq_zero (fun k hk=>if_neg (nh k hk))]

/-- Every point contributes one radix digit at its doubled position. -/
def code (P : Finset ℤ) (left : ℤ) := ∑k∈P,radix^(2*k-left).toNat

private theorem digit_power (i j : ℕ) : digit (radix^j) i=if i=j then 1 else 0 := by
  have r : 1<radix := by decide
  rw [FiniteSieve.SimdWords.digit_div]
  by_cases le : i≤j
  · rw [←Nat.pow_sub_mul_pow radix le,Nat.mul_div_cancel _ (pow_pos (by omega) _)]
    by_cases e : i=j
    · simp [e,Nat.mod_eq_of_lt r]
    · have z : 0<j-i := by omega
      have dv : radix∣radix^(j-i) := dvd_pow_self _ (by omega)
      simp [e,Nat.mod_eq_zero_of_dvd dv]
  · have small : radix^j<radix^i := Nat.pow_lt_pow_right r (by omega)
    simp [Nat.div_eq_of_lt small,show i≠j by omega]

theorem code_digit (P : Finset ℤ) (left : ℤ) (positive : ∀k∈P,left≤2*k) (i : ℕ) :
    digit (code P left) i=hit P (left+i) := by
  classical
  induction P using Finset.induction_on generalizing i with
  | empty => simp [code,hit,FiniteSieve.SimdWords.digit_div]
  | @insert x P hx ih =>
    have p (k : ℤ) (h : k∈P) := positive k (mem_insert_of_mem h)
    have px := positive x (mem_insert_self ..)
    simp only [code,sum_insert hx,hit] at ⊢
    change digit (radix^(2*x-left).toNat+code P left) i = (if left+i=2*x then 1 else 0)+hit P (left+i)
    rw [FiniteSieve.SimdWords.digit_add,digit_power,ih p]
    · congr 1
      have eq : i=(2*x-left).toNat ↔ left+(i:ℤ)=2*x := by omega
      simp only [eq]
    · intro k _
      rw [digit_power,ih p]
      have l:=hit_le P (left+k)
      have r : 2<radix := by decide
      split_ifs <;> omega

end LegendreP2.Greaves.Wheel
