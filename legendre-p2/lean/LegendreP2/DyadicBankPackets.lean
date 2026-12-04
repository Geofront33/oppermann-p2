module

public import LegendreP2.DyadicButhePackets

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset DyadicBlockMachine FiniteSieve

def bankBounds (v : ℕ) : ℕ×ℕ :=
  let t:=tally v (SimdReciprocal.bins 0)
  ((t.2-t.1)/2^22,Elementary.up t.2 (2^22))

def bankPacket (k : ℕ) :=
  let b:=bankBounds (k+1)
  implicitPacket (2^min 50 (k/4)) b.1 b.2

private theorem rounded_above (m : ℕ) {p : ℕ} (pr : 0<p) :
    (Elementary.up m p:ℝ)≤(m:ℝ)/p+1 := by
  have h : Elementary.up m p*p≤m+p := (Nat.div_mul_le_self (m+p-1) p).trans (by omega)
  have t : (Elementary.up m p:ℝ)≤((m:ℝ)+p)/p :=
    (le_div_iff₀ (Nat.cast_pos.mpr pr)).mpr (by exact_mod_cast h)
  simpa [add_div,div_self (Nat.cast_ne_zero.mpr pr.ne' : (p:ℝ)≠0)] using t

/-- The sum of the 70-bit ceilings and the exact prime count enclose the
48-bit mass without enumerating the primes a second time. -/
theorem bank_bounds {v : ℕ} (lo : 1≤v) (hi : v≤88) :
    ((bankBounds v).1:ℝ)≤Q*∑p∈blockPrimes v,(p:ℝ)⁻¹ ∧
    (Q:ℝ)*(∑p∈blockPrimes v,(p:ℝ)⁻¹)≤(bankBounds v).2 := by
  unfold bankBounds;rw [actual_tally lo hi]
  let B:=blockPrimes v
  let N:=∑p∈B,Elementary.up (2^70) p
  let M:=∑p∈B,(p:ℝ)⁻¹
  have up:=sum_le_sum (s:=B) (fun p hp=>coeff_up (2^70) p (mem_block.mp hp).1.pos)
  have down:=sum_le_sum (s:=B) (fun p hp=>rounded_above (2^70) (mem_block.mp hp).1.pos)
  push_cast at up down
  have low : (N:ℝ)≤2^70*M+B.card := by
    dsimp [N,M];push_cast;norm_num;simpa [mul_sum,div_eq_mul_inv,sum_add_distrib] using down
  have high : (2:ℝ)^70*M≤N := by
    dsimp [N,M];push_cast;norm_num;simpa [mul_sum,div_eq_mul_inv] using up
  change (((N-B.card)/2^22:ℕ):ℝ)≤Q*M ∧ (Q:ℝ)*M≤Elementary.up N (2^22)
  constructor
  · by_cases enough : B.card≤N
    · have round : (((N-B.card)/2^22:ℕ):ℝ)*(2:ℝ)^22≤((N:ℝ)-B.card) := by
        rw [←Nat.cast_sub enough];exact_mod_cast Nat.div_mul_le_self (N-B.card) (2^22)
      norm_num [Q] at low round ⊢;linarith only [low,round]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge enough)];simp only [Nat.zero_div,Nat.cast_zero];dsimp [M];positivity
  · apply le_trans _ (coeff_up N (2^22) (by decide))
    apply (le_div_iff₀ (by norm_num : 0<((2^22:ℕ):ℝ))).mpr
    norm_num [Q] at high ⊢;linarith only [high]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sizes : ∀ i : Fin 48,
    let k:=40+i.val
    let x:=2^min 50 (k/4)
    let b:=bankBounds (k+1)
    2≤x ∧ b.2<Q ∧ hNum x b.2<Q := by decide +kernel

theorem bankPacket_sound {k : ℕ} (start : 40≤k) (stop : k+1≤88) :
    (bankPacket k).Sound (blockPrimes (k+1)) := by
  have size:=sizes ⟨k-40,by omega⟩
  dsimp only at size;rw [show 40+(k-40)=k by omega] at size
  have m:=bank_bounds (by omega : 1≤k+1) stop
  exact implicit_sound _ (fun _ hp=>(mem_block.mp hp).1) size.1
    (fun _ hp=>DyadicPrimeMass.smallest_in_block hp) m.1 m.2 size.2.1 size.2.2

end LegendreP2.Rosser.Groups
