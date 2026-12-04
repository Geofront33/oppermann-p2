module

public import LegendreP2.JointStateBounds

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit checkedMulDiv)
noncomputable section
set_option maxHeartbeats 650000

def oldPrice (e : ℕ→ℕ→ℕ) (x m v : ℕ) (u : Bool) (j : ℕ) :=
  (previous m (FiniteSieve.flip u j) j v).scalar e count x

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

def hold (e : ℕ→ℕ→ℕ) (x m : ℕ) (u : Bool) := (Expr.get (jointIndex m u) 0).scalar e count x

theorem old_zero (e : ℕ→ℕ→ℕ) (x m v : ℕ) (hm : m≤1) (u : Bool) :
    oldPrice e x m v u 0=hold e x m u := by simp [oldPrice,hold,previous,FiniteSieve.flip,hm,min_eq_right hm]

theorem old_first (e : ℕ→ℕ→ℕ) (x m v : ℕ) (u : Bool) :
    oldPrice e x m v u 1=(previous m (!u) 1 v).scalar e count x := by
  simp [oldPrice,FiniteSieve.flip]

theorem old_second (e : ℕ→ℕ→ℕ) (x m v : ℕ) (u : Bool) :
    oldPrice e x m v u 2=(previous m u 2 v).scalar e count x := by
  simp [oldPrice,FiniteSieve.flip]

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

end
end LegendreP2.Joint.Packed
