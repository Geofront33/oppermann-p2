module

public import LegendreP2.DyadicBlockRefundCell

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)

def pairBox (v t : ℕ) := blockPrimes v ×ˢ blockPrimes t
noncomputable def boxMass (n v t : ℕ) :=
  ∑r∈pairBox v t, DyadicMass.pairRefund n 2097 1027 r

theorem firstScale_nonneg (n : ℕ) : 0≤firstScale n :=
  mul_nonneg (Nat.cast_nonneg _) (V_pos (B:=prefixPrimes 212) (fun p hp=>(mem_prefix.mp hp).1)).le

private theorem fee_rounding {v t l : ℕ} (hv : 0<v) :
    (boxFee v t l:ℝ)*1027/S ≤
      (lowerMass v:ℝ)/S*((lowerMass t:ℝ)/S)*((balance l:ℝ)/S)*((rDen:ℝ)/rNum v)*(1070-v-t:ℕ) := by
  have rn : 0<(rNum v:ℝ) := by unfold rNum; push_cast; positivity
  have unit : 0<(S:ℝ) := by norm_num [S]
  have d := Nat.div_mul_le_self (lowerMass v*lowerMass t*balance l*rDen*(1070-v-t)) (S^2*rNum v*1027)
  change boxFee v t l*(S^2*rNum v*1027) ≤ _ at d
  have q : (boxFee v t l:ℝ)*(S^2*(rNum v:ℝ)*1027)≤(lowerMass v:ℝ)*lowerMass t*balance l*rDen*(1070-v-t:ℕ) := by exact_mod_cast d
  field_simp
  linarith only [q]

theorem fee_physical (theta : DyadicPrimeMass.Theta4) {n v t K : ℕ} {w : Pair}
    (hn : 0<n) (hv : 212<v) (ht : v<t) (live : v+t<K) (cl : v+t≤1070)
    (physical : TrueWord n (prefixPrimes v) K w) :
    (boxFee v t (digit (lane w false) (v+t)):ℝ)*1027*firstScale n ≤ S*boxMass n v t := by
  let l := digit (lane w false) (v+t)
  let Y := (1070-v-t:ℕ)
  let C : ℝ := (Y:ℝ)*((balance l:ℝ)/S*((rDen:ℝ)/rNum v))*firstScale n
  have cp : 0≤C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (firstScale_nonneg _)
  have eqY : (Y:ℝ)=1070-(v:ℝ)-t := by
    dsimp [Y]; rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; norm_num
  have single (p q : ℕ) (hp : p∈blockPrimes v) (hq : q∈blockPrimes t) :
      C*((p:ℝ)⁻¹*(q:ℝ)⁻¹)≤DyadicMass.pairRefund n 2097 1027 (p,q) := by
    have raw := live_pair_lower theta hn hv ht live physical hp hq
    have lower := mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg (α:=ℝ) Y)
    obtain ⟨_,ps⟩ := member_score (by omega : 15≤v) hp
    obtain ⟨_,qs⟩ := member_score (by omega : 15≤t) hq
    have weight : (Y:ℝ)≤max 0 (2097-1027-(score p+score q)) :=
      (show (Y:ℝ)≤2097-1027-(score p+score q) by rw [eqY]; linarith).trans (le_max_right ..)
    have e := DyadicMass.pairRefund_bound n 2097 1027 (DyadicPrimeMass.boundary v) Y (p,q)
      ((DyadicMass.mem_primesBelow.mp ((cutoff_prefix v) ▸ (mem_sdiff.mp hp).1)).2) weight
    rw [show DyadicMass.primesBelow (DyadicPrimeMass.boundary v)=prefixPrimes v from (cutoff_prefix v).symm] at e
    exact (show C*((p:ℝ)⁻¹*(q:ℝ)⁻¹)=_ by dsimp [C,l]; ring).le.trans (lower.trans e)
  let mass := fun v=>∑p∈blockPrimes v,(p:ℝ)⁻¹
  have sum : C*(mass v*mass t) ≤ boxMass n v t := by
    rw [boxMass,pairBox,sum_product]
    unfold mass
    rw [sum_mul,Finset.mul_sum]
    apply sum_le_sum; intro p hp
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum; intro q hq
    exact single p q hp hq
  have cmp := mul_le_mul (lowerMass_actual theta hv) (lowerMass_actual theta (hv.trans ht))
    (by positivity) (by positivity)
  have small := (mul_le_mul_of_nonneg_left cmp cp).trans sum
  let fee := boxFee v t l
  have floor := mul_le_mul_of_nonneg_right (fee_rounding (v:=v) (t:=t) (l:=l) (by omega)) (firstScale_nonneg n)
  have total : (fee:ℝ)*1027*firstScale n / S ≤ boxMass n v t := calc
    _ = (fee:ℝ)*1027/S*firstScale n := by ring
    _ ≤ _ := floor
    _ = C*((lowerMass v:ℝ)/S*((lowerMass t:ℝ)/S)) := by dsimp [C,Y]; ring
    _ ≤ _ := small
  simpa only [mul_comm (boxMass ..)] using (div_le_iff₀ (by norm_num [S] : 0<(S:ℝ))).mp total

theorem unique_block {v t p : ℕ} (hv : p∈blockPrimes v) (ht : p∈blockPrimes t) : v=t := by
  obtain ⟨_,lv,uv⟩:=mem_block.mp hv
  obtain ⟨_,lt,ut⟩:=mem_block.mp ht
  by_contra ne
  rcases lt_or_gt_of_ne ne with less|more
  · exact uv.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : v≤t-1)).trans lt)
  · exact ut.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : t≤v-1)).trans lv)

theorem box_total {n : ℕ} (hn : 1≤n) (boxes : Finset (ℕ×ℕ))
    (legit : ∀r∈boxes,212<r.1 ∧ r.1<r.2) :
    (∑r∈boxes,boxMass n r.1 r.2) ≤
       ∑m∈Dyadic.survivors n 2096, WindowMass.weight n m*WeightedCertificate.refund 2097 1027 m := by
  let f := fun r : ℕ×ℕ=>pairBox r.1 r.2
  have dis : (boxes: Set (ℕ×ℕ)).PairwiseDisjoint f := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro r ha hb
    obtain ⟨p,q⟩:=mem_product.mp ha
    obtain ⟨p',q'⟩:=mem_product.mp hb
    exact ne (Prod.ext (unique_block p p') (unique_block q q'))
  let pairs:=boxes.biUnion f
  have valid (r : ℕ×ℕ) (hr : r∈pairs) : r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ Dyadic.cutoff 2096≤r.1 := by
    obtain ⟨b,hb,mem⟩:= mem_biUnion.mp hr
    obtain ⟨p,q⟩:=mem_product.mp mem
    obtain ⟨pr,pl,pu⟩:=mem_block.mp p
    obtain ⟨qr,ql,qu⟩:=mem_block.mp q
    obtain ⟨left,right⟩:=legit b hb
    have pp : r.1<r.2 := (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp
      (pu.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : b.1≤b.2-1)).trans ql))
    refine ⟨pr,qr,pp,le_of_not_gt ?_⟩
    intro hh
    have ep : r.1∈prefixPrimes 212 := by
      rw [cutoff_prefix,DyadicMass.mem_primesBelow]; exact ⟨pr,hh⟩
    exact (mem_prefix.mp ep).2.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 212≤b.1-1)).trans pl)
  have bound := DyadicMass.actual_refund (n:=n) (a:=2096) hn 2097 1027 pairs
    (fun r=>(r.1:ℝ)+1) (fun r=>max 0 (2097-1027-(score r.1+score r.2))) (by
      intro r hr; obtain ⟨p,q,lt,cut⟩:=valid r hr
      exact ⟨p,q,lt,cut,by linarith,le_rfl⟩)
  change (∑r∈pairs,DyadicMass.pairRefund n 2097 1027 r)≤_ at bound
  simpa only [pairs,Finset.sum_biUnion dis,f,boxMass] using bound

end LegendreP2.DyadicBlockMachine
