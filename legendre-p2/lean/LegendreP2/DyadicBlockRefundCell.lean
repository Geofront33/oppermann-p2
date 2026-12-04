module

public import LegendreP2.DyadicBlockBase
public import LegendreP2.DyadicMassRounding
public import LegendreP2.DyadicProductRatio
public import LegendreP2.DyadicPairBoxes

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)

noncomputable def firstScale (n : ℕ) : ℝ := n*V (prefixPrimes 212)

def lowerMass (v : ℕ) := (DyadicPrimeMass.massLower S (v-1) v).toNat
def rDen : ℕ := 212*36^4
def rNum (v : ℕ) := v*(36^4+65)
def balance (l : ℕ) := S-l

def boxFee (v t l : ℕ) :=
  lowerMass v*lowerMass t*balance l*rDen*(1070-v-t) / (S^2 * rNum v * 1027)

theorem lowerMass_actual (theta : DyadicPrimeMass.Theta4) {v : ℕ} (hv : 212<v) :
    (lowerMass v:ℝ)/S≤∑p∈blockPrimes v,(p:ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  have ha : a+1≤a+4 := by omega
  have h := (DyadicPrimeMass.rounded_mass theta S (a:=a) (b:=a+1) (by omega) ha (by omega)).1
  rw [block_eq_dyadic (by omega)]
  have non : 0≤DyadicPrimeMass.massLower S a (a+1) := le_max_left .. 
  apply (div_le_iff₀ (by norm_num [S] : 0<(S:ℝ))).mpr
  have lift : ((lowerMass (a+1):ℕ):ℝ)=(DyadicPrimeMass.massLower S a (a+1):ℝ) := by
    unfold lowerMass
    rw [Nat.add_sub_cancel,←Int.cast_natCast,Int.toNat_of_nonneg non]
  rw [lift]
  simpa only [one_div,mul_comm] using h

theorem ratio_first (theta : DyadicPrimeMass.Theta4) {v : ℕ} (hv : 212≤v) :
    V (prefixPrimes 212)≤(rNum v:ℝ)/rDen*V (prefixPrimes v) := by
  have base : (36:ℝ)≤Real.log (DyadicPrimeMass.boundary 212) := by
    rw [DyadicPrimeMass.boundary_log]; linarith only [Real.log_two_gt_d9]
  have q := (DyadicPrimeMass.cutoff_product_ratios theta (by decide : 4<212) hv (by norm_num : (26:ℝ)≤36) base).1.2
  have pos : 0<(v:ℝ) := by exact_mod_cast (by omega : 0<v)
  have b := (div_le_iff₀ (div_pos pos (by norm_num : (0:ℝ)<212))).mp q
  have ep (u : ℕ) : DyadicMass.primesBelow (DyadicPrimeMass.boundary u)=prefixPrimes u := (cutoff_prefix u).symm
  simp only [ep] at b
  have vp := V_pos (B:=prefixPrimes v) (fun p hp=>(mem_prefix.mp hp).1)
  have e : (1+65/36^4)*((v:ℝ)/(212:ℝ))=(rNum v:ℝ)/rDen := by
    simp [rNum,rDen]; ring
  rw [e] at b
  exact (div_le_iff₀ vp).mp b

private theorem scored_block {p v : ℕ} (hv : 15≤v) (hp : p∈blockPrimes v) : Scored p v := by
  obtain ⟨_,l,u⟩:=mem_block.mp hp
  refine ⟨?_,u.le⟩
  calc
    2^(14*v) ≤ 2^((v-1)*15) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(v-1))^15 := pow_mul ..
    _ ≤ (p^4)^15 := Nat.pow_le_pow_left l _
    _ = _ := (pow_mul ..).symm

theorem marked_product_scored {p q v t : ℕ} (vv : 15≤v) (tt : 15≤t)
    (hp : p∈blockPrimes v) (hq : q∈blockPrimes t) : Scored (p*q) (v+t) := by
  have a := scored_block vv hp
  have b := scored_block tt hq
  exact ⟨by simpa only [Nat.mul_add,pow_add,mul_pow] using Nat.mul_le_mul a.1 b.1,
    by simpa only [pow_add,mul_pow] using Nat.mul_le_mul a.2 b.2⟩

theorem member_score {p v : ℕ} (hv : 15≤v) (hp : p∈blockPrimes v) :
    (v:ℝ)-1≤score p ∧ score p≤v := by
  have ep : p∈prefixPrimes v := (mem_sdiff.mp hp).1
  have hm (k : ℕ) : p∈prefixPrimes k ↔ p.Prime ∧ (p:ℝ)<DyadicPrimeMass.boundary k := by
    rw [cutoff_prefix,DyadicMass.mem_primesBelow]; rfl
  obtain ⟨pr,hi⟩:= (hm v).mp ep
  have low : DyadicPrimeMass.boundary (v-1)≤p :=
    le_of_not_gt (fun h=>(mem_sdiff.mp hp).2 ((hm _).mpr ⟨pr,h⟩))
  have pp := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  have l := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) pp).mpr low
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) pp).mpr hi.le
  rw [Nat.cast_sub (by omega : 1≤v),Nat.cast_one] at l
  unfold score; constructor <;> linarith

private theorem actual_nonneg (n d : ℕ) (P : Finset ℕ) : 0≤raw n d P := by
  apply sum_nonneg; intro m _
  split_ifs
  · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · rfl

theorem live_pair_lower (theta : DyadicPrimeMass.Theta4) {n v t K : ℕ} {w : Pair}
    (hn : 0<n) (hv : 212<v) (ht : v<t) (live : v+t<K) (physical : TrueWord n (prefixPrimes v) K w)
    {p q : ℕ} (hp : p∈blockPrimes v) (hq : q∈blockPrimes t) :
    (balance (digit (lane w false) (v+t)):ℝ)/S*((rDen:ℝ)/rNum v)*
       firstScale n*((p:ℝ)⁻¹*(q:ℝ)⁻¹) ≤ raw n (p*q) (prefixPrimes v) := by
  let l:=digit (lane w false) (v+t)
  have pn := (mem_block.mp hp).1.pos
  have qn := (mem_block.mp hq).1.pos
  have pq := Nat.mul_pos pn qn
  have state := (physical (p*q) (v+t) pq (marked_product_scored (by omega) (by omega) hp hq) live).1
  let P:=prefixPrimes v
  let Vz:=V (prefixPrimes 212)
  have vp := V_pos (B:=P) (fun j h=>(mem_prefix.mp h).1)
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pn
  have qpos : 0<(q:ℝ) := Nat.cast_pos.mpr qn
  have s0 : 0<(S:ℝ) := by norm_num [S]
  have rn : 0<(rNum v:ℝ) := by dsimp [rNum]; push_cast; positivity
  have rd : 0<(rDen:ℝ) := by norm_num [rDen]
  have ratio := ratio_first theta hv.le
  have RV : (rDen:ℝ)/rNum v*Vz ≤ V P := by
    apply (le_of_mul_le_mul_right (a:=(rNum v:ℝ)/rDen) _ (div_pos rn rd))
    calc
      _ = Vz := by field_simp
      _ ≤ _ := by simpa [mul_comm,P,Vz] using ratio
  have net : (balance l:ℝ)/S*V P≤T n (p*q) P := by
    by_cases hl : l≤S
    · simp only [balance,Nat.cast_sub hl,sub_div,div_self s0.ne']
      apply (le_div_iff₀ vp).mp
      change -((l:ℝ)/S)≤T n (p*q) P/V P-1 at state
      linarith
    · simp [balance,Nat.sub_eq_zero_of_le (le_of_not_ge hl)]
      exact mul_nonneg (by positivity) (actual_nonneg ..)
  have price : (balance l:ℝ)/S*((rDen:ℝ)/rNum v)*Vz≤T n (p*q) P := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left RV (by positivity)).trans net
  simp only [T,Nat.cast_mul] at price
  change (balance l:ℝ)/S*((rDen:ℝ)/rNum v)*((n:ℝ)*Vz)*((p:ℝ)⁻¹*(q:ℝ)⁻¹) ≤ _
  calc
    _ = ((balance l:ℝ)/S*((rDen:ℝ)/rNum v)*Vz)*((n:ℝ)/(p*q)) := by ring
    _ ≤ ((p*q:ℝ)/n*raw n (p*q) P)*((n:ℝ)/(p*q)) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = _ := by field_simp; rfl

end LegendreP2.DyadicBlockMachine
