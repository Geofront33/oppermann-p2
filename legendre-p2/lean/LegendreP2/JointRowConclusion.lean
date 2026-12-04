module

public import LegendreP2.JointWindow
public import LegendreP2.BuchstabTwoCutSums

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteSieve FiniteTriangle BuchstabTwoCut Cutpoints
noncomputable section
set_option maxRecDepth 12000

def rowNet (low high bits J Y : ℕ) (baseNeg : ℤ) (cost : ℕ→ℕ) : ℤ :=
  let lam:=3*Y-J
  let initial := -ceilZ (baseNeg*lam) Y
  initial-smallFee cost (SimdReciprocal.bins bits)-highFee (Y-2816) cost-
    Elementary.up (lam*spanSquareCost Grid.Q (2^bits) low (high-8)) Y

theorem marked_readout {C : ℝ} (hd : Dusart56 C) {n bits J Y : ℕ}
    (bitsBound : bits≤22) (live : 2816≤Y) (cost : ℕ→ℕ)
    (fee : ∀p : ℕ,p.Prime → 2^bits≤p → (p:ℝ)<edge Y →
      (p:ℝ)*((Grid.Q:ℝ)/H n)*localFee n (2^bits) p J Y / Y≤cost (smallScore p)) :
    (Grid.Q:ℝ)/H n*(∑m∈Richert.rough n (2^bits:ℕ),g n m*marked J Y m)/Y ≤
      (smallFee cost (SimdReciprocal.bins bits):ℝ)+highFee (Y-2816) cost := by
  have total:=score_buckets hd bits bitsBound (Y-2816) cost
  rw [show 2816+(Y-2816)=Y by omega] at total
  rw [sum_localFee,mul_sum,sum_div]
  apply le_trans _ total
  apply sum_le_sum
  intro p hp
  obtain ⟨h,z⟩:=mem_filter.mp hp
  obtain ⟨upper,pr⟩:=Nat.mem_primesBelow.mp h
  apply (le_div_iff₀ (Nat.cast_pos.mpr pr.pos : (0:ℝ)<p)).mpr
  apply le_trans _ (fee p pr z (Nat.lt_ceil.mp upper))
  apply le_of_eq;ring

private theorem window_height {n high : ℕ} (hn : 1≤n) (h : (n+1)^128≤2^high) :
    Greaves.score (n^2+2*n:ℕ)≤(2*high:ℕ) := by
  have p : (0:ℝ)<(n^2+2*n:ℕ) := by exact_mod_cast (show 0<n^2+2*n by nlinarith)
  have l:=Real.logb_le_logb_of_le (b:=2) (by norm_num) p
    (show ((n^2+2*n:ℕ):ℝ)≤((n:ℝ)+1)^2 by push_cast;nlinarith)
  have u:=Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<((n:ℝ)+1)^128)
    (show ((n:ℝ)+1)^128≤(2:ℝ)^high by exact_mod_cast h)
  rw [Real.logb_pow] at l
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at u
  unfold Greaves.score
  push_cast
  push_cast at l
  norm_num at u
  linarith only [l,u]

set_option maxHeartbeats 800000 in
/-- Integer row margin for the first volume's joint sieve. The base and
every local mark refer to precisely the same square window. -/
theorem inSquare_of_row {C : ℝ} (hd : Dusart56 C) {n low high bits Y : ℕ} {baseNeg : ℤ}
    {cost : ℕ→ℕ} (early : 4096≤low) (ordered : low≤high) (bitsBound : 1≤bits ∧ bits≤22)
    (live : 2816≤Y) (lamPos : 2*high≤3*Y) (small : 2*high≤2*Y+128*bits)
    (lo : 2^low≤(n+1)^128) (hi : (n+1)^128≤2^high)
    (base : -(baseNeg:ℝ)≤(Grid.Q:ℝ)/H n*(∑m∈Richert.rough n (2^bits:ℕ),g n m))
    (fee : ∀p : ℕ,p.Prime → 2^bits≤p → (p:ℝ)<edge Y →
      (p:ℝ)*((Grid.Q:ℝ)/H n)*localFee n (2^bits) p (2*high:ℕ) Y / Y≤cost (smallScore p))
    (positive : 0<rowNet low high bits (2*high) Y baseNeg cost) : InSquare n := by
  let J:=2*high
  let lam:=3*Y-J
  have y : 0<Y := by omega
  have hn : 1≤n := by
    by_contra! nn
    rw [show n=0 by omega,Nat.zero_add,one_pow] at lo
    have :=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤low by omega)
    omega
  have zz : 2≤2^bits := by simpa using Nat.pow_le_pow_right (by decide : 0<2) bitsBound.1
  have am : (lam:ℝ)=3*(Y:ℝ)-(J:ℝ) := by dsimp only [lam,J];rw [Nat.cast_sub lamPos];push_cast;rfl
  have mult : 0≤(lam:ℝ)/Y := div_nonneg (Nat.cast_nonneg lam) (Nat.cast_nonneg Y)
  have sc : 0≤(Grid.Q:ℝ)/H n := div_nonneg (Nat.cast_nonneg _) (by unfold H;linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have charge:=marked_readout hd bitsBound.2 live cost fee
  have hi8 : 8≤high := by omega
  have sq:=spanSquareCost_sound (Q:=Grid.Q) (e:=high-8) early zz lo
    (show (n+1)^128≤2^(high-8+8) by simpa only [Nat.sub_add_cancel hi8] using hi)
  have ls:=up_real (lam*spanSquareCost Grid.Q (2^bits) low (high-8)) Y y
  have lb:=ceilZ_bound (baseNeg*lam) y
  push_cast only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast] at ls lb
  have cash : (0:ℝ)< -(ceilZ (baseNeg*lam) Y:ℝ)-smallFee cost (SimdReciprocal.bins bits)-
      highFee (Y-2816) cost-Elementary.up (lam*spanSquareCost Grid.Q (2^bits) low (high-8)) Y := by
    change 0< -ceilZ (baseNeg*lam) Y-(smallFee cost (SimdReciprocal.bins bits):ℤ)-(highFee (Y-2816) cost:ℤ)-(Elementary.up (lam*spanSquareCost Grid.Q (2^bits) low (high-8)) Y:ℤ) at positive
    exact_mod_cast positive
  have left:=mul_le_mul_of_nonneg_right sq mult
  have right:=mul_le_mul_of_nonneg_right base mult
  refine inSquare_of_marks (z:=((2^bits:ℕ):ℝ)) (J:=J) (Y:=Y) hn (by exact_mod_cast (by omega : 1<2^bits))
    (Nat.cast_nonneg _) (am ▸ Nat.cast_nonneg lam) ?_ (window_height hn hi) ?_
  · unfold Greaves.score
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    dsimp [J];push_cast;exact_mod_cast (by omega : (2:ℤ)*high-2*Y≤128*((bits:ℤ)*1))
  · apply lt_of_mul_lt_mul_left (a:=((Grid.Q:ℝ)/H n)/Y) _ (div_nonneg sc (Nat.cast_nonneg _))
    rw [←am]
    dsimp only [J] at charge ⊢
    push_cast only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul] at left right charge ⊢
    ring_nf at left right lb ls charge cash ⊢
    linarith only [left,right,lb,ls,charge,cash]

end
end LegendreP2.Joint
