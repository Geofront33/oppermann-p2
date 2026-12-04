module

public import LegendreP2.JointStreamStates

public import LegendreP2.JointRuleCandidates

@[expose] public section

namespace LegendreP2.Joint.Packed.Stream
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
open Simd (Agrees words)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable [Layout]

theorem order_bound {C : ℝ} (hd : Dusart56 C) {n low i d x m j : ℕ} {s : State}
    (mSmall : m≤1) (cl : Cell low (i+1) d x) (anchor : (m+1)*level (i+1)≤4*x)
    (room : 4*x+j*level (i+1)≤stop) (old : StateSound n low i s) (hard : EmptyBounds n low i s.hard)
    (b after : Pair) (c₁ c₂ : ℕ) (u : Bool) (parity : u=decide (Even j))
    (corr : (0<((j+1:ℕ):ℤ)*(level (i+1)-rebate:ℕ)-amount m x) →
      4*x+(j+1)*level (i+1)≤stop) :
    let v:=level (i+1)
    let z:=(digit s.hard.a (x+(j+1)*(v/4)):ℤ)
    let c:=((j+1:ℕ):ℤ)*(v-rebate:ℕ)-amount m x
    let f:=oldPrice (env b s after c₁ c₂) x m v u
    physical n (i+1) d u (amount m x) ≤
      ((∑t∈range (j+1),if t=0 then f t else addterm Grid.Q (group i) (f t) t)+
       max 0 c*addterm Grid.Q (group i) z (j+1):ℤ) := by
  let v:=level (i+1)
  let P:=medium i
  let B:=block i
  let price:=oldPrice (env b s after c₁ c₂) x m v u
  let a:=amount m x
  let wt:=(v-rebate:ℕ)
  let z:=(digit s.hard.a (x+(j+1)*(v/4)):ℤ)
  have cert:=group_cert hd (le_refl stop) i
  have cost:=@candidate Grid.Q n d stop base P B (group i) u j (medium_disjoint i)
    (charge (i+1)) (by intro q h;rw [charge_old h];exact (charge_bounds h).1)
    a wt (Int.natCast_nonneg _) (by intro q h;simpa only [Int.cast_natCast] using charge_block h)
    cert (by decide) (by
      intro q h;apply cl.cop;rw [←First.prior_union (level_mono i)];exact mem_union_right _ h)
    (Or.inl parity) (by rw [group_score];omega) price z (by
      intro t ht U sub
      have ok:=Nat.mul_le_mul_right v ht
      exact previous_bound mSmall cl anchor (by change 4*x+j*v≤stop at room;change 4*x+t*v≤stop;omega)
        old hard b after c₁ c₂ sub (FiniteSieve.flip u t)) (by
      intro h
      have live:=corr h
      refine ⟨by rw [group_score];omega,?_⟩
      intro U sub
      have pc:=valid_old cl sub live
      have upper:=(hard _ _ pc).1
      change emptyMass Grid.Q n (d*divisor U) (base∪medium i)≤(z:ℝ)
      rw [joined];exact_mod_cast upper)
  rw [signed_eq,show P∪B=medium (i+1) from medium_succ i] at cost
  exact cost

private theorem addterm_pos (g : Group) (n j : ℕ) :
    addterm Grid.Q g (n:ℤ) j=(((n*g.high j+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [addterm,if_pos (Int.natCast_nonneg n),ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num
  omega

theorem corrected_extra {i x m j : ℕ} (jj : j≤1) (b : Pair) (s : State) (after : Pair)
    {c₁ c₂ : ℕ} (h₁ : checkedMulDiv count s.hard.a ((group i).high 1) true=some c₁)
    (h₂ : checkedMulDiv count s.hard.a ((group i).high 2) true=some c₂)
    (room : (0<((j+1:ℕ):ℤ)*(level (i+1)-rebate:ℕ)-amount m x) →
      4*x+(j+1)*level (i+1)≤stop) :
    let v:=level (i+1)
    let e:=env b s after c₁ c₂
    let z:=(digit s.hard.a (x+(j+1)*(v/4)):ℤ)
    let c:=((j+1:ℕ):ℤ)*(v-rebate:ℕ)-amount m x
    (extra (residual m) (v-rebate) v j).scalar e count x =
      max 0 c*addterm Grid.Q (group i) z (j+1) := by
  let v:=level (i+1)
  let t:=x+(j+1)*(v/4)
  let c:=((j+1:ℕ):ℤ)*(v-rebate:ℕ)-amount m x
  change linear (((j+1)*(v-rebate):ℕ)-(amount m x:ℤ)) (env b s after c₁ c₂ (10+j) t)
    (-(env b s after c₁ c₂ 12 t:ℤ)) = max 0 c * _
  rw [Nat.cast_mul]
  change linear c _ _=max 0 c*addterm Grid.Q (group i) (digit s.hard.a t:ℤ) (j+1)
  by_cases hp : 0<c
  · have gr:=room hp
    have same : 4*t=4*x+(j+1)*v := by
      dsimp [t];rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 4 (j+1),Nat.mul_assoc,Nat.mul_div_cancel' (level_four (i+1))]
    have ht : t<count := by change 4*x+(j+1)*v≤26239 at gr;unfold count;omega
    rw [linear,if_pos hp.le,max_eq_right hp.le,addterm_pos]
    apply congrArg (fun k : ℤ=>c*k)
    interval_cases j
    · change ((digit c₁ t:ℕ):ℤ)=_
      exact congrArg (fun a : ℕ=>(a:ℤ)) (SimdWords.checkedMulDiv_get h₁ ht)
    · change ((digit c₂ t:ℕ):ℤ)=_
      exact congrArg (fun a : ℕ=>(a:ℤ)) (SimdWords.checkedMulDiv_get h₂ ht)
  · rw [max_eq_left (le_of_not_gt hp),zero_mul]
    have zero : env b s after c₁ c₂ 12 t=0 := by simp [env,regs,digit,SimdWords.width]
    rw [zero];by_cases eq : c=0
    · simp [eq,linear]
    · simp [linear,show ¬0≤c by omega]

theorem fallback_bound {n low i d x m : ℕ} (cl : Cell low (i+1) d x) (baseW after : Pair)
    (baseOK : EmptyBounds n low 0 baseW) (afterOK : EmptyBounds n low (i+1) after)
    (s : State) (c₁ c₂ : ℕ) (u : Bool) :
    let a:=residual m
    let b:=level (i+1)-rebate
    let e:=env baseW s after c₁ c₂
    physical n (i+1) d u (amount m x) ≤
      ((if u then Expr.add (.hard (constant b) 0 1 0) (.hard (.sub a (constant b)) 4 5 0)
        else Expr.hard (.sub (.num 0) a) 4 5 0).scalar e count x:ℝ) := by
  let b:=(level (i+1)-rebate:ℕ)
  have f:=fallback_mass (b:=(b:ℤ)) (Int.natCast_nonneg _) (A:=base) (P:=medium (i+1))
    n Grid.Q d (charge (i+1)) (by intro q h;exact ⟨(charge_bounds h).1,by simpa only [Int.cast_natCast] using (charge_bounds h).2.2⟩) (amount m x)
  rw [joined] at f
  have hb:=baseOK d x (cell_base cl)
  change emptyMass Grid.Q n d base≤(digit baseW.a x:ℝ) ∧ -emptyMass Grid.Q n d base≤ -(digit baseW.b x:ℝ) at hb
  have hn:=afterOK d x cl
  have bounds (q : ℤ) : (q:ℝ)*emptyMass Grid.Q n d (First.prior (level (i+1)))≤
      (linear q (digit after.a x) (-(digit after.b x:ℤ)):ℝ) :=
    linear_ge (by simpa using hn.1) (by simpa using hn.2)
  have raw:=(linear_ge (c:=(b:ℤ)) (u:=emptyMass Grid.Q n d base) (x:=(digit baseW.a x:ℤ))
    (y:=-(digit baseW.b x:ℤ)) (by simpa only [Int.cast_natCast] using hb.1) (by simpa only [Int.cast_neg,Int.cast_natCast] using hb.2))
  cases u
  · change -1*jointMass _ _ _ _ _ _ _ ≤ (linear (0-amount m x) (digit after.a x) (-(digit after.b x:ℤ)):ℝ)
    rw [zero_sub,neg_one_mul]
    exact f.2.trans (by simpa using bounds (-amount m x))
  · change 1*jointMass _ _ _ _ _ _ _ ≤ ((linear (b:ℤ) (digit baseW.a x) (-(digit baseW.b x:ℤ))+linear (amount m x-b) (digit after.a x) (-(digit after.b x:ℤ)):ℤ):ℝ)
    rw [one_mul,Int.cast_add]
    apply f.1.trans
    apply add_le_add raw
    simpa only [Int.cast_sub,Int.cast_natCast] using bounds (amount m x-b)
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
end LegendreP2.Joint.Packed.Stream
