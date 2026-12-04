module

public import LegendreP2.JointRuleCandidates

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

private theorem offered {v : ℝ} (e : ℕ→ℕ→ℕ) (x cut : ℕ) {prev next : Expr}
    (old : v≤(prev.scalar e count x:ℝ))
    (new : 4*x≤cut → v≤(next.scalar e count x:ℝ)) :
    v≤((offer cut prev next).scalar e count x:ℝ) := by
  simp only [offer,Expr.scalar]
  split_ifs with ok
  · rw [Int.cast_min];exact le_min (new (by omega)) old
  · exact old

theorem rule_sound {C : ℝ} (hd : Dusart56 C) {n low i d x m : ℕ} {s : State} {baseW after : Pair}
    {c₁ c₂ : ℕ} (h₁ : checkedMulDiv count s.hard.a ((group i).high 1) true=some c₁)
    (h₂ : checkedMulDiv count s.hard.a ((group i).high 2) true=some c₂)
    (baseOK : EmptyBounds n low 0 baseW) (beforeOK : EmptyBounds n low i s.hard)
    (afterOK : EmptyBounds n low (i+1) after) (known : StateSound n low i s)
    (cl : Cell low (i+1) d x) (hm : m≤1) (anchor : (m+1)*level (i+1)≤4*x) (u : Bool) :
    physical n (i+1) d u (amount m x) ≤
      ((rule (group i) m u).scalar (env baseW s after c₁ c₂) count x:ℝ) := by
  let v:=level (i+1)
  let b:=v-rebate
  let A:=intercept m
  let e:=env baseW s after c₁ c₂
  let value:=fun u=>physical n (i+1) d u (amount m x)
  let raw:=fun u=>Expr.get (jointIndex m u) 0
  let fb:=fun (u : Bool)=> if u then Expr.add (.hard (constant b) 0 1 0) (.hard (.sub (residual m) (constant b)) 4 5 0)
    else Expr.hard (.sub (.num 0) (residual m)) 4 5 0
  have bv (u : Bool) : value u≤((fb u).scalar e count x:ℝ):=fallback_bound cl baseW after baseOK afterOK s c₁ c₂ u
  have addr:=cl.live
  have cap : 4*x≤stop := by unfold count at addr;unfold stop;omega
  have xp : 0<4*x := by
    have a:=anchor;rw [Nat.succ_mul] at a;have :=level_min (i+1);omega
  have a_eq : amount m x=(A:ℤ)-(4*x:ℕ) := rfl
  have order (j : ℕ) (u : Bool) (parity : u=decide (Even j)) (ok : 4*x+j*v≤stop)
      (corr : 0<((j+1:ℕ):ℤ)*(b:ℕ)-amount m x → 4*x+(j+1)*v≤stop) :=
    order_bound hd hm cl anchor ok known beforeOK baseW after c₁ c₂ u parity corr
  have sup0 (ok : 4*x≤max (stop-v) (A-b)) :
      value true≤((Expr.add (raw true) (extra (residual m) b v 0)).scalar e count x:ℝ) := by
    have cor : 0<((0+1:ℕ):ℤ)*(b:ℕ)-amount m x → 4*x+(0+1)*v≤stop := by
      rw [a_eq];simp only [zero_add,Nat.cast_one,one_mul];omega
    have h:=order 0 true (by decide) (by simpa using cap) cor
    change _≤(((raw true).scalar e count x+(extra (residual m) b v 0).scalar e count x:ℤ):ℝ)
    rw [corrected_extra (i:=i) (x:=x) (m:=m) (j:=0) (by decide) baseW s after h₁ h₂ cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,if_true,old_zero _ _ _ _ hm,hold] using h
  have low1 (ok : 4*x≤min (stop-v) (max (stop-2*v) (A-2*b))) :
      value false≤((Expr.add (prefix₁ (group i) m false) (extra (residual m) b v 1)).scalar e count x:ℝ) := by
    have cor : 0<((1+1:ℕ):ℤ)*(b:ℕ)-amount m x → 4*x+(1+1)*v≤stop := by
      rw [a_eq];simp only [Nat.cast_add,Nat.cast_one];omega
    have h:=order 1 false (by decide) (by omega) cor
    change _≤(((prefix₁ (group i) m false).scalar e count x+(extra (residual m) b v 1).scalar e count x:ℤ):ℝ)
    rw [corrected_extra (i:=i) (x:=x) (m:=m) (j:=1) (by decide) baseW s after h₁ h₂ cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,if_true,one_ne_zero,if_false,
      old_zero _ _ _ _ hm,old_first,prefix₁,Expr.scalar,group_score,hold,value,e,v,scalarTerm,addterm] using h
  have upper2 (ok : 4*x≤min (stop-2*v) (A-3*b)) :
      value true≤((Expr.add (prefix₁ (group i) m true) (.term ((group i).low 2) ((group i).high 2)
        (previous m true 2 v))).scalar e count x:ℝ) := by
    have sign : ((2+1:ℕ):ℤ)*(b:ℕ)-amount m x≤0 := by rw [a_eq];simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one];omega
    have h:=order 2 true (by decide) (by omega) (by omega)
    dsimp only [] at h
    rw [max_eq_left sign,zero_mul,add_zero] at h
    simpa only [sum_range_succ,sum_range_zero,zero_add,if_true,one_ne_zero,OfNat.ofNat_ne_zero,if_false,
      old_zero _ _ _ _ hm,old_first,old_second,prefix₁,Expr.scalar,group_score,hold,value,e,v,scalarTerm,addterm] using h
  have active : ¬ x<((m+1)*(group i).score+3)/4 := by rw [group_score];omega
  unfold rule
  rw [Expr.scalar,if_neg active]
  cases u
  · simp only [Bool.false_eq_true,if_false,group_score]
    exact offered e x _ (bv false) low1
  · simp only [if_true,group_score]
    exact offered e x _ (offered e x _ (bv true) sup0) upper2

end
end LegendreP2.Joint.Packed
