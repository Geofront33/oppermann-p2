module

public import LegendreP2.DyadicFineDiagonal

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1000000

def orderedBox (v t : ℕ) := (pairBox v t).filter (fun r=>r.1<r.2)
noncomputable def orderedMass (n v t : ℕ) :=
  ∑r∈orderedBox v t,DyadicMass.pairRefund n 2097 1027 r

theorem off_diagonal {v t : ℕ} (lt : v<t) : orderedBox v t=pairBox v t := by
  apply filter_true_of_mem
  intro r hr
  obtain ⟨p,q⟩:=mem_product.mp hr
  exact (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp
    ((mem_block.mp p).2.2.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : v≤t-1)).trans (mem_block.mp q).2.1))

def diagonalFee (v l : ℕ) :=
  lowerMass v*(lowerMass v-1)*balance l*rDen*(1070-v-v) / (2*S^2*rNum v*1027)

theorem diagonal_physical (theta : DyadicPrimeMass.Theta4) {n v : ℕ} {w : Pair} (hn : 0<n)
    (low : 212<v) (upper : v≤312) (state : Word 16 n 4241 (prefixPrimes v) w) :
    (diagonalFee v (projected w false (v+v)):ℝ)*1027*firstScale n ≤ S*orderedMass n v v := by
  let B:=blockPrimes v
  let m:=lowerMass v
  let l:=projected w false (v+v)
  let k:=1070-v-v
  let C:ℝ := k*((balance l:ℝ)/S*((rDen:ℝ)/rNum v))*firstScale n
  have s0 : 0<(S:ℝ) := by norm_num [S]
  have v0 : 0<(rNum v:ℝ) := by unfold rNum;push_cast;positivity
  have cp : 0≤C := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg
    (div_nonneg (Nat.cast_nonneg (balance l)) s0.le) (div_nonneg (Nat.cast_nonneg rDen) v0.le))) (firstScale_nonneg _)
  have cap (p : ℕ) (hp : p∈B) : (p:ℝ)⁻¹≤1/(S:ℝ) := by
    have u : S^4≤p^4 := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 172≤v-1)).trans (mem_block.mp hp).2.1
    have z : S≤p := (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp u
    rw [←one_div];exact one_div_le_one_div_of_le s0 (by exact_mod_cast z)
  have mass:=ordered_mass B (fun p=>(p:ℝ)⁻¹) (m:=(m:ℝ)/S) (fun _ _=>by positivity) cap
    (lowerMass_actual theta low) (by positivity)
  have minus : ((m-1:ℕ):ℝ)/S≤max 0 ((m:ℝ)/S-1/S) := by
    by_cases hl : 1≤m
    · rw [Nat.cast_sub hl,Nat.cast_one,sub_div];apply le_max_right
    · have h:m=0 := by omega
      simp [h]
  have mass' := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left minus (by positivity : 0≤(m:ℝ)/S)) (by norm_num : (0:ℝ)≤2)).trans mass
  have single (r : ℕ×ℕ) (h : r∈orderedBox v v) :
      C*((r.1:ℝ)⁻¹*(r.2:ℝ)⁻¹)≤DyadicMass.pairRefund n 2097 1027 r := by
    obtain ⟨p,q⟩:=mem_product.mp (mem_filter.mp h).1
    have sco := marked_product_scored (by omega : 15≤v) (by omega : 15≤v) p q
    have bd : (r.1*r.2)^16≤2^(4*(v+v)) := by
      rw [Nat.mul_comm 4 (v+v),pow_mul,show (r.1*r.2)^16=((r.1*r.2)^4)^4 by rw [←pow_mul]]
      exact Nat.pow_le_pow_left sco.2 4
    have raw := pair_lower theta hn low.le (mem_block.mp p).1.pos (mem_block.mp q).1.pos bd (by omega) state
    obtain ⟨_,ps⟩:=member_score (by omega : 15≤v) p
    obtain ⟨_,qs⟩:=member_score (by omega : 15≤v) q
    have wk : (k:ℝ)≤max 0 (2097-1027-(score r.1+score r.2)) := by
      apply le_trans _ (le_max_right ..)
      unfold k;rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;linarith only [ps,qs]
    have e:=DyadicMass.pairRefund_bound n 2097 1027 (DyadicPrimeMass.boundary v) k r
      ((DyadicMass.mem_primesBelow.mp ((cutoff_prefix v) ▸ (mem_sdiff.mp p).1)).2) wk
    rw [show DyadicMass.primesBelow (DyadicPrimeMass.boundary v)=prefixPrimes v from (cutoff_prefix v).symm] at e
    exact (show C*((r.1:ℝ)⁻¹*(r.2:ℝ)⁻¹)=(k:ℝ)*_ by dsimp [C,l,projected];ring).le.trans
      ((mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg k)).trans e)
  have cost : C*((m:ℝ)/S*(((m-1:ℕ):ℝ)/S)/2)≤orderedMass n v v := by
    apply (mul_le_mul_of_nonneg_left mass' cp).trans
    rw [mul_sum];exact sum_le_sum single
  have floor:=Nat.div_mul_le_self (m*(m-1)*balance l*rDen*k) (2*S^2*rNum v*1027)
  change diagonalFee v l*(2*S^2*rNum v*1027) ≤ _ at floor
  have f : (diagonalFee v l:ℝ)*(2*S^2*(rNum v:ℝ)*1027) ≤ (m:ℝ)*(m-1:ℕ)*balance l*rDen*k := by exact_mod_cast floor
  apply le_trans _ (mul_le_mul_of_nonneg_left cost s0.le)
  dsimp only [C]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right f (firstScale_nonneg n)]

end LegendreP2.DyadicBlockMachine.Fine
