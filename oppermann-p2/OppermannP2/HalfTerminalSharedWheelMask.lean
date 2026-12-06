import OppermannP2.HalfTerminalSharedWheelSeed

/-! Construct the exact point mask for the clipped wheel by concatenating
short blocks. The checker uses this formula rather than search over phases. -/

namespace OppermannP2.HalfTerminalSharedWheel

open Finset LegendreP2 Greaves.Wheel
open FiniteSieve.SimdWords

private theorem tile_mem_iff {W : ℕ} (hp : 0 < W) (k : ℤ) :
    k ∈ tile W (classes W) ↔ -(W:ℤ) ≤ k ∧ k < 2*W ∧ k.gcd W = 1 := by
  have wz : 0 < (W:ℤ) := by exact_mod_cast hp
  constructor
  · intro h
    obtain ⟨⟨r,j⟩,positions,eq⟩ := mem_image.mp h
    obtain ⟨hr,hj⟩ := mem_product.mp positions
    have rg := classes_range hr
    change r+j*(W:ℤ)=k at eq
    rw [←eq]
    have divisible : (r+j*(W:ℤ)).gcd W=1 := by
      rw [←Int.gcd_emod,Int.add_mul_emod_self_right,Int.emod_eq_of_lt rg.1 rg.2]
      exact (mem_filter.mp hr).2
    refine ⟨?_,?_,divisible⟩ <;>
      simp only [threePeriods,mem_insert,mem_singleton] at hj <;>
      rcases hj with rfl|rfl|rfl <;> simp <;> omega
  · rintro ⟨lower,upper,cop⟩
    let r := k%(W:ℤ)
    let j := k/(W:ℤ)
    have r0 : 0 ≤ r := Int.emod_nonneg _ wz.ne'
    have rW : r < (W:ℤ) := Int.emod_lt_of_pos _ wz
    have hr : r ∈ classes W := by
      apply mem_filter.mpr
      exact ⟨mem_Ico.mpr ⟨r0,rW⟩,by simpa only [r,Int.gcd_emod] using cop⟩
    have eq : r+j*(W:ℤ)=k := by
      rw [mul_comm j]
      exact Int.emod_add_mul_ediv k W
    have left : -1 ≤ j := by
      by_contra! small
      have prod := mul_le_mul_of_nonneg_right (show j ≤ -2 by omega) wz.le
      omega
    have right : j ≤ 1 := by
      by_contra! large
      have prod := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ j by omega) wz.le
      omega
    have hj : j ∈ threePeriods := by
      simp only [threePeriods,mem_insert,mem_singleton]
      omega
    exact mem_image.mpr ⟨(r,j),mem_product.mpr ⟨hr,hj⟩,eq⟩

private theorem hit_iff (points : Finset ℤ) (x : ℤ) :
    hit points x = if x%2=0 ∧ x/2 ∈ points then 1 else 0 := by
  classical
  by_cases live : x%2=0 ∧ x/2 ∈ points
  · rw [ite_eq_left live,hit,sum_eq_single (x/2)]
    · rw [ite_eq_left (by omega : x=2*(x/2))]
    · intro k _ hk
      exact ite_eq_right (by omega : ¬x=2*k)
    · exact fun hn => (hn live.2).elim
  · rw [ite_eq_right live,hit]
    apply sum_eq_zero
    intro k hk
    exact ite_eq_right (by intro h; exact live ⟨by omega,by rwa [show x/2=k by omega]⟩)

def pointLane (W i : ℕ) : ℕ :=
  if i < 6*W ∧ i%2=0 ∧ ((i:ℤ)/2-W).gcd W=1 then 1 else 0

theorem pointLane_sound {W : ℕ} (positive : 0 < W) (i : ℕ) :
    pointLane W i=hit (tile W (classes W)) (-(2*(W:ℤ))+i) := by
  rw [pointLane,hit_iff]
  simp only [tile_mem_iff positive]
  have divide : (-(2*(W:ℤ))+i)/2=(i:ℤ)/2-W := by omega
  have parity : (-(2*(W:ℤ))+i)%2=0 ↔ i%2=0 := by omega
  rw [divide]
  apply if_congr
  · constructor
    · rintro ⟨room,even,gcd⟩
      refine ⟨parity.mpr even,by omega,by omega,gcd⟩
    · rintro ⟨even,_,room,gcd⟩
      exact ⟨by omega,parity.mp even,gcd⟩
  · rfl
  · rfl

def maskChunk (W start : ℕ) : ℕ → ℕ
  | 0 => pointLane W start
  | k+1 => mix (2^k) (maskChunk W start k) (radix^(2^k)*maskChunk W (start+2^k) k)

theorem maskChunk_digit (W start depth i : ℕ) :
    digit (maskChunk W start depth) i=if i<2^depth then pointLane W (start+i) else 0 := by
  induction depth generalizing i start with
  | zero =>
    by_cases h : pointLane W start = 0
    · simp only [maskChunk,h,digit_div,Nat.zero_div,Nat.zero_mod,pow_zero]
      split
      next before => rw [show i=0 by omega,Nat.add_zero,h]
      next => rfl
    have one : pointLane W start = 1 := by unfold pointLane at *; split at * <;> simp_all
    cases i with
    | zero => simp [maskChunk,one,digit_div,radix,width]
    | succ i =>
      have small : 1 < radix^(i+1) := one_lt_pow₀ (by decide : 1<radix) (by omega)
      simp [maskChunk,one,digit_div,Nat.div_eq_of_lt small]
  | succ depth ih =>
    rw [maskChunk,mix_get]
    by_cases left : i<2^depth
    · have inside : i<2^(depth+1) := by rw [pow_succ]; omega
      simp only [ite_eq_left left,ih,ite_eq_left inside]
    · let upper := maskChunk W (start+2^depth) depth
      have shifted : drop (radix^(2^depth)*upper) (2^depth)=upper := by
        unfold drop
        rw [Nat.shiftRight_eq_div_pow,pow_mul,←radix,Nat.mul_div_cancel_left]
        exact pow_pos (by decide : 0<radix) _
      have extract : digit (radix^(2^depth)*upper) i=digit upper (i-2^depth) := calc
        _ = digit (radix^(2^depth)*upper) (2^depth+(i-2^depth)) := by
          congr 1
          omega
        _ = _ := by rw [←digit_drop,shifted]
      rw [ite_eq_right left,extract]
      dsimp only [upper]
      rw [ih]
      have equivalent : i-2^depth<2^depth ↔ i<2^(depth+1) := by rw [pow_succ]; omega
      have index : start+2^depth+(i-2^depth)=start+i := by omega
      simp only [equivalent,index]

theorem maskChunk_sound {W depth : ℕ} (positive : 0 < W) (fits : 6*W ≤ 2^depth) (i : ℕ) :
    digit (maskChunk W 0 depth) i=hit (tile W (classes W)) (-(2*(W:ℤ))+i) := by
  rw [maskChunk_digit,zero_add,←pointLane_sound positive]
  by_cases live : i<2^depth
  · simp [live]
  · simp [live,pointLane,show ¬i<6*W by omega]

#print axioms pointLane_sound
#print axioms maskChunk_sound

end OppermannP2.HalfTerminalSharedWheel

