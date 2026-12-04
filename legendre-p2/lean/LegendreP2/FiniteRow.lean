module

public import LegendreP2.FiniteMarkTotal

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset FiniteTriangle Cutpoints

private theorem H_positive (n : ℕ) : 0<H n := by unfold H; positivity

def Y (e : ℕ) := e-90
def W (e : ℕ) := 2*(e+8)
def lam (e : ℕ) := 3*Y e-W e
def cubeExp (e : ℕ) := (W e+383)/384
def baseExp (e : ℕ) := (e+127)/128

def spanSquareCost (Q z low high : ℕ) :=
  Elementary.up (2*Q) (z-1) + Elementary.up (4*Q*2^(cubeExp high)) (2^(baseExp low))

def squareCost (Q z e : ℕ) := spanSquareCost Q z e e

def baseCost (t : Table) (e : ℕ) := -ceilZ (t.neg 0 * lam e) (Y e)

def net (e z : ℕ) (bs : Bins) : ℤ :=
  let t := row e bs
  baseCost t e - smallCost t (Y e) z - tailCost t (e-2906) - squareCost Grid.Q z e

private theorem W_bound {e n : ℕ} (hi : (n+1)^128 ≤ 2^(e+8)) :
    ((n^2+2*n:ℕ):ℝ) ≤ edge (W e) := by
  have b : (n:ℝ)+1 ≤ edge (e+8:ℕ) := by simpa using (scored_iff _ _).mp hi
  calc
    _ ≤ ((n:ℝ)+1)^2 := by push_cast; nlinarith
    _ ≤ (edge (e+8:ℕ))^2 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg n) zero_le_one) b 2
    _ = _ := by
      rw [edge,edge,←Real.rpow_mul_natCast (by norm_num)]
      congr 1; simp only [W,Nat.cast_mul,Nat.cast_ofNat]; ring

private theorem lambda_eq {e : ℕ} (he : 4096≤e) :
    3-Real.log (edge (W e))/Real.log (edge (Y e)) = (lam e:ℝ)/Y e := by
  have hY : 0<Y e := by unfold Y; omega
  have hW : W e≤3*Y e := by unfold W Y; omega
  have y : (Y e:ℝ)≠0 := by exact_mod_cast hY.ne'
  have lg : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [edge,Real.log_rpow (by norm_num : (0:ℝ)<2),lam,Nat.cast_sub hW,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem baseCost_sound {Q n top z e : ℕ} {t : Table} (old : Sound Q n top z.primesBelow t)
    (he : 4096≤e) :
    (baseCost t e:ℝ) ≤ (Q:ℝ)/H n*((3-Real.log (edge (W e))/Real.log (edge (Y e)))*
      ∑ m∈Richert.rough n z, g n m) := by
  have yr : 0<Y e := by unfold Y; omega
  have h := base_readout old
  have a := mul_le_mul_of_nonneg_right h (div_nonneg (Nat.cast_nonneg (lam e)) (Nat.cast_nonneg (Y e)))
  have b := ceilZ_bound (t.neg 0*lam e) yr
  rw [baseCost, Int.cast_neg,lambda_eq he]
  push_cast only [Int.cast_mul,Int.cast_natCast] at b
  calc
    _ ≤ -((t.neg 0:ℝ) * (lam e:ℝ) / (Y e:ℝ)) := neg_le_neg b
    _ = -(t.neg 0:ℝ) * ((lam e:ℝ)/(Y e:ℝ)) := by ring
    _ ≤ _ := a
    _ = _ := by ring

theorem spanSquareCost_sound {Q l e z n : ℕ} (he : 4096≤l) (hz : 2≤z)
    (hl : 2^l ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8)) :
    (Q:ℝ)/H n*(2*(2*(n:ℝ)/((z:ℝ)-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ))) ≤
      spanSquareCost Q z l e := by
  have height := row_height he hl
  have b : (2:ℝ)^(baseExp l) ≤ H n := by
    apply le_trans _ height
    rw [←Real.rpow_natCast,edge]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr
    exact_mod_cast Nat.div_mul_le_self (l+127) 128
  have rt : ((n^2+2*n:ℕ):ℝ)^(1/3:ℝ) ≤ (2:ℝ)^(cubeExp e) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (W_bound hu) (by norm_num : 0≤(1/3:ℝ))).trans
    rw [edge,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : W e ≤ 384*cubeExp e := by unfold cubeExp; omega
    have hr : (W e:ℝ)≤384*(cubeExp e:ℝ) := by exact_mod_cast h
    linarith
  have hH := H_positive n
  have z₁ : 0<(z:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<z by omega))
  have a : (Q:ℝ)/H n*(2*(2*(n:ℝ)/((z:ℝ)-1))) ≤ (2*(Q:ℝ))/((z:ℝ)-1) := by
    have hn : 2*(n:ℝ)≤H n := by unfold H; linarith
    have h' := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Q)
    apply (le_div_iff₀ z₁).mpr
    rw [show (Q:ℝ)/H n * (2*(2*(n:ℝ)/((z:ℝ)-1)))*((z:ℝ)-1)=2*((Q:ℝ)*(2*n))/H n by
      field_simp]
    apply (div_le_iff₀ hH).mpr
    linarith only [h']
  have c : (Q:ℝ)/H n*(2*(2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ))) ≤
      4*(Q:ℝ)*(2:ℝ)^(cubeExp e)/(2:ℝ)^(baseExp l) := by
    have hr := div_le_div_of_nonneg_right rt hH.le
    have hrr := div_le_div_of_nonneg_left (by positivity : 0≤(2:ℝ)^(cubeExp e))
      (by positivity : 0<(2:ℝ)^(baseExp l)) b
    calc
      _ = 4*(Q:ℝ)*(((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)/H n) := by ring
      _ ≤ 4*(Q:ℝ)*((2:ℝ)^(cubeExp e)/(2:ℝ)^(baseExp l)) :=
        mul_le_mul_of_nonneg_left (hr.trans hrr) (mul_nonneg (by norm_num) (Nat.cast_nonneg Q))
      _ = _ := by ring
  have a' := up_real (2*Q) (z-1) (by omega)
  have c' := up_real (4*Q*2^(cubeExp e)) (2^(baseExp l)) (Nat.two_pow_pos _)
  conv_rhs => rw [spanSquareCost,Nat.cast_add]
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub (by omega : 1≤z),Nat.cast_one] at a' c'
  calc
    _ = _+_ := by rw [mul_add,mul_add]
    _ ≤ _ := add_le_add (a.trans a') (c.trans c')

theorem squareCost_sound {Q e z n : ℕ} (he : 4096≤e) (hz : 2≤z)
    (hl : 2^e ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8)) :
    (Q:ℝ)/H n*(2*(2*(n:ℝ)/((z:ℝ)-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ))) ≤
      squareCost Q z e :=
  spanSquareCost_sound he hz hl hu

theorem inSquare_of_span_costs {l e n z top : ℕ} {t : Table} (old : Sound Grid.Q n top z.primesBelow t)
    (hlo : 4096≤l) (he : 4096≤e) (hz : 2≤z) (hl : 2^l ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8))
    {marks : ℝ} (m : (Grid.Q:ℝ)/H n*(∑ u∈Richert.rough n z, g n u*Richert.charges (edge (Y e)) u) ≤ marks)
    (checked : marks + spanSquareCost Grid.Q z l e < baseCost t e) : InSquare n := by
  have hY : 0<Y e := by unfold Y; omega
  have hy : 1<edge (Y e) := Real.one_lt_rpow (by norm_num) (div_pos (by exact_mod_cast hY) (by norm_num))
  have h1 : 1≤n := by
    by_contra! hh
    have hn' : n=0 := by omega
    rw [hn'] at hl
    have hge := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤l by omega)
    simp at hl; omega
  apply Richert.inSquare_of_margin (z:=(z:ℝ)) (y:=edge (Y e)) (X:=edge (W e)) h1
    (by exact_mod_cast (show 1<z by omega)) hy (W_bound hu)
  · rw [lambda_eq he,div_le_iff₀ (by exact_mod_cast hY),one_mul]
    exact_mod_cast (by unfold lam W Y; omega : lam e ≤ Y e)
  dsimp only
  have hscale : 0<(Grid.Q:ℝ)/H n := div_pos (by norm_num [Grid.Q]) (H_positive n)
  apply lt_of_mul_lt_mul_left (a:=(Grid.Q:ℝ)/H n) _ hscale.le
  have b := baseCost_sound old he
  have s := spanSquareCost_sound (Q:=Grid.Q) hlo hz hl hu
  rw [mul_sub]
  linarith only [b,s,m,checked]

theorem inSquare_of_costs {e n z top : ℕ} {t : Table} (old : Sound Grid.Q n top z.primesBelow t)
    (he : 4096≤e) (hz : 2≤z) (hl : 2^e ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8))
    {marks : ℝ} (m : (Grid.Q:ℝ)/H n*(∑ u∈Richert.rough n z, g n u*Richert.charges (edge (Y e)) u) ≤ marks)
    (checked : marks + squareCost Grid.Q z e < baseCost t e) : InSquare n :=
  inSquare_of_span_costs old he he hz hl hu m checked

/-- One Boolean integer comparison is sufficient for an entire real dyadic
row once its actual small-prime list and the cited Dusart estimate are supplied. -/
theorem inSquare_of_net {C : ℝ} (hd : Dusart56 C) {e n z : ℕ} (bs : Bins)
    (he : 4096≤e) (hz : 2≤z) (zmax : z≤2^22)
    (hl : 2^e ≤ (n+1)^128) (hu : (n+1)^128 ≤ 2^(e+8))
    (covered : contents bs=z.primesBelow) (hn : (bs.flatMap Prod.snd).Nodup)
    (primes : ∀ c∈bs, 0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1)
    (checked : 0<net e z bs) : InSquare n := by
  let t := row e bs
  have old : Sound Grid.Q n (e+127+512) z.primesBelow t := covered ▸ row_sound e n bs he hl hn primes
  have eqY : 2816+(e-2906)=Y e := by unfold Y; omega
  have m := mark_readout (K:=e-2906) hd old zmax (by omega)
  rw [eqY] at m
  change 0 < baseCost t e - smallCost t (Y e) z - tailCost t (e-2906) - (squareCost Grid.Q z e : ℤ) at checked
  have checked' : (0:ℝ)< (baseCost t e:ℝ) - smallCost t (Y e) z - tailCost t (e-2906) - squareCost Grid.Q z e :=
    by exact_mod_cast checked
  exact inSquare_of_costs old he hz hl hu m (by linarith only [checked'])

end LegendreP2.FiniteSieve
