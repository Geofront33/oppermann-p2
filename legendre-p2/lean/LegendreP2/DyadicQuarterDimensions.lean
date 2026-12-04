module

public import LegendreP2.DyadicQuarterFees

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open Finset DoubleMark BlockSieve
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

theorem height {n a : ℕ} (hn : 0<n) (lo : (a:ℝ)≤score (n^2+2*n)) :
    (2:ℝ)^((a:ℝ)/8)≤(n:ℝ)+1 := by
  let X:=n^2+2*n
  have xp : 0<(X:ℝ) := by dsimp [X];positivity
  change (a:ℝ)≤4*Real.logb 2 (X:ℝ) at lo
  have low : (2:ℝ)^((a:ℝ)/4)≤(X:ℝ) := (Real.le_logb_iff_rpow_le (by norm_num) xp).mp (by linarith)
  apply (pow_le_pow_iff_left₀ (by positivity : 0≤(2:ℝ)^((a:ℝ)/8)) (by positivity) (by decide : 2≠0)).mp
  rw [←Real.rpow_mul_natCast (by norm_num),show (a:ℝ)/8*(2:ℕ)=a/4 by push_cast;ring]
  dsimp [X] at low;push_cast at low
  nlinarith only [low]

private theorem upper_cap {z : ℤ} (hz : z≤384) : Grid.upper z≤16*Grid.Q := by
  let k:=z/128;let j:=(z%128).toNat
  have cap:=(Grid.cell_bounds (by dsimp [j];omega : j<128)).2.2
  change (if 0≤k then (Grid.cell j).2*2^k.toNat else if 44≤(-k).toNat then 1
    else Elementary.up (Grid.cell j).2 (2^(-k).toNat))≤16*Grid.Q
  split_ifs with kk large
  · have bound : k.toNat≤3 := by dsimp [k];omega
    have f:=Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide : 0<2) bound)
    omega
  · decide
  · have bound : (-k).toNat≤43 := by omega
    have d:=Nat.pow_le_pow_right (by decide : 0<2) bound
    unfold Elementary.up
    apply (Nat.div_le_self ..).trans
    change (Grid.cell j).2+2^(-k).toNat-1≤16*Grid.Q
    change 2^(-k).toNat≤Grid.Q at d
    omega

theorem coordinate_bound {n d s a : ℕ} (hn : 0<n) (amin : 2096≤a) (lo : (a:ℝ)≤score (n^2+2*n))
    (live : s<4241) (sc : d^16≤2^s) : (d:ℝ)/n≤(coord a s:ℝ)/S := by
  let z:=8*(s:ℤ)-16*(a:ℤ)
  have ap:=height hn lo
  have low : (2:ℝ)^(262:ℕ)≤(2:ℝ)^((a:ℝ)/8) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have q : (2096:ℝ)≤a := by exact_mod_cast amin
    norm_num;linarith
  have nlarge : 16*Grid.Q≤n := by
    have q : (16*Grid.Q:ℕ)+1≤2^262 := by decide
    have big : (((16*Grid.Q:ℕ)+1:ℕ):ℝ)≤(n:ℝ)+1 :=
      (show (((16*Grid.Q:ℕ)+1:ℕ):ℝ)≤(2:ℝ)^(262:ℕ) by exact_mod_cast q).trans (low.trans ap)
    exact_mod_cast (by push_cast at big;linarith : (16:ℝ)*Grid.Q≤n)
  have up := upper_cap (show z≤384 by dsimp [z];omega)
  have dp : (d:ℝ)≤(2:ℝ)^((s:ℝ)/16) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 16≠0)).mp
    rw [←Real.rpow_mul_natCast (by norm_num),show (s:ℝ)/16*(16:ℕ)=s by push_cast;ring,Real.rpow_natCast]
    exact_mod_cast sc
  have eq : Cutpoints.edge (z:ℝ)=(2:ℝ)^((s:ℝ)/16)/(2:ℝ)^((a:ℝ)/8) := by
    unfold Cutpoints.edge;rw [←Real.rpow_sub (by norm_num)];congr 1;dsimp [z];push_cast;ring
  have ub:=Grid.upper_bound z
  rw [eq,←mul_div_assoc,div_le_iff₀ (by positivity)] at ub
  have adjust : (Grid.upper z:ℝ)≤n := by exact_mod_cast up.trans nlarge
  have den:=mul_le_mul_of_nonneg_left ap (Nat.cast_nonneg (Grid.upper z))
  have prod:=mul_le_mul_of_nonneg_left dp (Nat.cast_nonneg Grid.Q)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num [S] : 0<(S:ℝ))]
  change _≤((Grid.upper z+1:ℕ):ℝ)*_
  push_cast
  change (d:ℝ)*(Grid.Q:ℝ)≤_
  nlinarith only [prod,ub,den,adjust]

end LegendreP2.DyadicBlockMachine.Fine.Quarter
