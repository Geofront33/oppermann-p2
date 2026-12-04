module

public import LegendreP2.JointStreamFlow
public import LegendreP2.JointFlexibleReadout

@[expose] public section

namespace LegendreP2.Joint.Packed.Stream
open Finset FiniteSieve FiniteTriangle Greaves Cutpoints
open SimdWords (digit)
noncomputable section
set_option maxRecDepth 16000

private theorem base_set : base=(2^16:ℕ).primesBelow := by
  change (BuchstabTwoCut.Fine.cut (128*16)).primesBelow=_
  rw [BuchstabTwoCut.Fine.cut_bit]

def cap (s : State) (Y k x : ℕ) : ℤ :=
  view s.up₀ x+linear ((Y:ℤ)-k-amount 0 x) (digit s.hard.a x) (-(digit s.hard.b x:ℤ))

/-- Move the stored affine root to the exact charge Y−k using the same
state's upper and lower zero-hit estimates. -/
theorem local_of_affine [Layout] {s : State} {l h n p i x : ℕ}
    (lower : 20000≤l) (order : l≤h) (upper : l≤E)
    (state : StateSound n l i s) (empty : EmptyBounds n l i s.hard)
    (pr : p.Prime) (z : 2^16≤p) (last : (p:ℝ)<edge (h-336:ℕ))
    (lev : level i≤smallScore p) (first : smallScore p+1+(E-l)≤4*x)
    (live : x<count) (spaceN : 2*level i+(h-336)≤2*h) :
    (p:ℝ)*((Grid.Q:ℝ)/H n)*localFee n (2^16) p (2*h:ℕ) (h-336:ℕ)/(h-336:ℕ)≤
      Elementary.up (cap s (h-336) (smallScore p) x).toNat (h-336) := by
  let k:=smallScore p
  have ktop : k<h-336 := (BuchstabTwoCut.score_lt_edge pr).mpr last
  have bot : 2048≤k := by
    by_contra! lt
    have neg:=(BuchstabTwoCut.score_lt_edge pr).mp lt
    change (p:ℝ)<(2:ℝ)^((2048:ℝ)/128) at neg
    rw [show (2048:ℝ)/128=(16:ℕ) by norm_num,Real.rpow_natCast] at neg
    exact neg.not_ge (by exact_mod_cast z)
  have edgek : edge k≤p := le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (lt_irrefl k))
  have realk : (k:ℝ)≤score p := (in_bucket_score (bucket_mem.mpr
    ⟨pr,edgek,(BuchstabTwoCut.score_lt_edge pr).mp (Nat.lt_succ_self k)⟩)).1
  change k+1+(E-l)≤4*x at first
  have left : E-l≤4*x := by omega
  have cl : Cell l i p x := by
    refine ⟨pr.pos,live,left,?_,?_⟩
    · exact (Nat.lt_log2_self (n:=p^128)).le.trans (Nat.pow_le_pow_right (by decide) (show k+1≤4*x-(E-l) by omega))
    · intro q hq
      have lt:=(Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hq).1)
      have below : (q:ℝ)<p := lt.trans_le (le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (not_lt.mpr lev)))
      exact (Nat.coprime_primes pr (Nat.mem_primesBelow.mp hq).2).mpr (by exact ne_of_gt (by exact_mod_cast below))
  have ss:=state p x 0 cl (by decide) (by simpa using (show level i≤4*x by omega)) true
  change (1:ℝ)*jointMass Grid.Q n p base (medium i) (charge i) (amount 0 x)≤(view s.up₀ x:ℝ) at ss
  rw [one_mul] at ss
  let a:=(h-336:ℕ)
  let d:=(a:ℤ)-k-amount 0 x
  have eh:=empty p x cl
  have ee : _ ∧ _ := eh
  rw [←joined] at ee
  have moved:=linear_ge (c:=d) (x:=(digit s.hard.a x:ℤ)) (y:=-(digit s.hard.b x:ℤ))
    (by simpa only [Int.cast_natCast] using ee.1) (by simpa only [Int.cast_neg,Int.cast_natCast] using ee.2)
  have capacity : jointMass Grid.Q n p (2^16:ℕ).primesBelow (medium i) (charge i) ((a:ℤ)-k)≤cap s a k x := by
    rw [←base_set,show (a:ℤ)-k=amount 0 x+d by dsimp [d];omega,joint_shift]
    exact (add_le_add ss moved).trans_eq (Int.cast_add ..).symm
  have JY : (2*h:ℕ)-(2*((h-336:ℕ)):ℝ)=rebate := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show 2*h=rebate+2*(h-336:ℕ) by unfold rebate;omega)
  have ky : (k:ℝ)≤(h-336:ℕ) := by exact_mod_cast ktop.le
  have space : 2*(level i:ℝ)≤(2*h:ℕ)-((h-336:ℕ):ℝ) := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast spaceN
  have rough : (2*h:ℕ)-(2*((h-336:ℕ)):ℝ)≤score (2^16:ℕ) := by
    rw [JY,score,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.logb_pow];norm_num only [Nat.cast_ofNat,Real.logb_self_eq_one (show (1:ℝ)<2 by norm_num)]
  have priceBound:=fee_of_joint_bound (a:=(a:ℤ)-k) (v:=level i) (by decide : 0<2^16)
    (show 0<(h-336:ℕ) by omega)
    rough realk ky space (by push_cast; rfl) (B:=medium i) (w:=charge i) (fun q hq=>by
      have b:=(bucket_mem.mp hq)
      have below : (q:ℝ)<p := b.2.2.trans_le (le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge pr).mpr (not_lt.mpr lev)))
      exact ⟨b.1,by exact_mod_cast below,(in_bucket_score hq).2,JY ▸ (charge_bounds hq).2.1⟩) capacity
  exact priceBound

end
end LegendreP2.Joint.Packed.Stream
