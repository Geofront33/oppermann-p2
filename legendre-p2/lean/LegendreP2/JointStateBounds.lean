module

public import LegendreP2.JointMediumGeometry

@[expose] public section

namespace LegendreP2.Joint.Packed
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints BlockSieve
open FiniteSieve.Packed (Pair)
open SimdWords (digit)
noncomputable section
set_option maxHeartbeats 700000

def amount (m x : ℕ) : ℤ := (intercept m:ℤ)-(4*x:ℕ)
def physical (n i d : ℕ) (u : Bool) (a : ℤ) :=
  sign u * jointMass Grid.Q n d base (medium i) (charge i) a

def StateSound (n low i : ℕ) (s : State) : Prop :=
  ∀d x m,Cell low i d x → m≤1 → (m+1)*level i≤4*x →
    ∀u,physical n i d u (amount m x)≤(view (s.word m u) x:ℝ)

theorem start_cells {s : State} {b : Pair} (h : start b=some s) (m : ℕ) (hm : m≤1) (u : Bool)
    (x : ℕ) (hx : x<count) :
    view (s.word m u) x=linear (if u then amount m x else -amount m x)
      (digit b.a x) (-(digit b.b x:ℤ)) := by
  simp only [start,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨p,hp,n,hn,r,hr,t,ht,rfl⟩:=h
  have get (m : ℕ) (u : Bool) (w : ℕ)
      (f : (Expr.hard (if u then residual m else .sub (.num 0) (residual m)) 0 1 0).run count coords (startRegs b)=some w) :
      view w x=linear (if u then amount m x else -amount m x) (digit b.a x) (-(digit b.b x:ℤ)) := by
    rw [Expr.run_get _ _ hx (coords_get hx) f]
    cases u <;> simp [Expr.scalar,residual,constant,amount,startRegs]
  interval_cases m <;> cases u
  · exact get _ _ _ hn
  · exact get _ _ _ hp
  · exact get _ _ _ ht
  · exact get _ _ _ hr

theorem start_sound {n low : ℕ} {s : State} {b : Pair} (hard : EmptyBounds n low 0 b)
    (h : start b=some s) : StateSound n low 0 s := by
  intro d x m cl hm _ u
  rw [start_cells h m hm u x cl.live]
  have ⟨p,q⟩:=hard d x cl
  change emptyMass Grid.Q n d base≤(digit b.a x:ℝ) at p
  change -emptyMass Grid.Q n d base≤ -(digit b.b x:ℝ) at q
  unfold physical
  rw [medium_zero,joint_start]
  cases u
  · simp only [sign,Bool.false_eq_true,if_false,neg_one_mul]
    simpa using linear_ge (x:=(digit b.a x:ℤ)) (y:=-(digit b.b x:ℤ)) (c:= -amount m x) (by simpa using p) (by simpa using q)
  · simp only [sign,if_true,one_mul]
    exact linear_ge (x:=(digit b.a x:ℤ)) (y:=-(digit b.b x:ℤ)) (c:=amount m x) (by simpa using p) (by simpa using q)

theorem prior_weight (i n : ℕ) (a : ℝ) :
    weighted base (medium i) (charge (i+1)) n a = weighted base (medium i) (charge i) n a := by
  funext m
  unfold weighted
  apply congrArg (fun z=>oldWeight n base m*z)
  let t:=hits (medium i) m
  have c : (∑q∈t,charge (i+1) q) =∑q∈t,charge i q :=
    sum_congr rfl (fun q h=>charge_old (mem_filter.mp h).1)
  change (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge (i+1) q else 0)=
    (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge i q else 0)
  rw [c]

theorem register_word (b h : Pair) (s : State) (c₁ c₂ m : ℕ) (hm : m≤1) (u : Bool) :
    regs b s h c₁ c₂ (jointIndex m u)=s.word m u := by interval_cases m <;> cases u <;> rfl

def env (b : Pair) (s : State) (after : Pair) (c₁ c₂ : ℕ) (col x : ℕ) :=
  digit (regs b s after c₁ c₂ col) x

theorem previous_bound {n low i d x m j : ℕ} {s : State} (mSmall : m≤1)
    (cl : Cell low (i+1) d x) (anchor : (m+1)*level (i+1)≤4*x)
    (room : 4*x+j*level (i+1)≤stop) (old : StateSound n low i s)
    (hard : EmptyBounds n low i s.hard) (b after : Pair) (c₁ c₂ : ℕ)
    {U : Finset ℕ} (hU : U∈(block i).powersetCard j) (u : Bool) :
    signedMass Grid.Q n (d*divisor U) (weighted base (medium i) (charge (i+1)) n
      ((amount m x:ℝ)-(j:ℝ)*(level (i+1)-rebate:ℕ))) u ≤
    ((previous m u j (level (i+1))).scalar (env b s after c₁ c₂) count x:ℝ) := by
  let v:=level (i+1)
  let t:=x+j*(v/4)
  let w:=m+j
  let slot:=min 1 w
  let D:=d*divisor U
  have q:=valid_old cl hU room
  change Cell low i D t at q
  have al : 4*(v/4)=v:=Nat.mul_div_cancel' (level_four (i+1))
  have addr : 4*t=4*x+j*v := by dsimp [t];rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 4 j,Nat.mul_assoc,al]
  have vv : rebate≤v := (by decide : rebate≤2048).trans (level_min (i+1))
  have vl : level i≤v:=level_mono i
  have sl : slot≤1:=min_le_left .. 
  have sa : (slot+1)*level i≤4*t := by
    have slw : slot≤w:=min_le_right ..
    have hor : (m+1)*v≤4*x:=anchor
    calc
      _≤(w+1)*v:=Nat.mul_le_mul (by omega) vl
      _=(m+1)*v+j*v:=by dsimp only [w];ring
      _≤4*t:=by omega
  have oldc := old D t slot q sl sa u
  have oldh:=hard D t q
  have inA : amount m x-(j:ℤ)*(v-rebate:ℕ)=amount w t := by
    simp only [amount,intercept,Nat.cast_add,Nat.cast_mul,Nat.cast_sub vv] 
    have aa : ((4*t:ℕ):ℤ)=((4*x:ℕ):ℤ)+j*v := by exact_mod_cast addr
    push_cast at aa; dsimp only [w];push_cast;dsimp only [rebate,Y] at *;linarith only [aa]
  have newR : (amount m x:ℝ)-(j:ℝ)*(v-rebate:ℕ)=(amount w t:ℝ) := by exact_mod_cast inA
  change signedMass Grid.Q n D (weighted base (medium i) (charge (i+1)) n
    ((amount m x:ℝ)-(j:ℝ)*(v-rebate:ℕ))) u≤_
  rw [newR,prior_weight,signed_eq]
  change physical n i D u (amount w t)≤_
  have shifted (col : ℕ) : (Expr.get col (j*(v/4))).scalar (env b s after c₁ c₂) count x=
      (env b s after c₁ c₂ col t:ℤ)-bias := if_pos q.live
  have read : (Expr.get (jointIndex slot u) (j*(v/4))).scalar (env b s after c₁ c₂) count x=
    view (s.word slot u) t := by rw [shifted]; unfold env view;rw [register_word _ _ _ _ _ _ sl]
  unfold previous
  change _≤((if w≤1 then _ else _:Expr).scalar _ _ _:ℝ)
  by_cases one : w≤1
  · rw [if_pos one,read,show slot=w from min_eq_right one] at *
    exact oldc
  · rw [if_neg one]
    have sg : slot=1:=min_eq_left (by omega)
    let z:=(w-1)*rebate
    have eqw : amount w t=amount slot t+(z:ℤ) := by
      unfold amount intercept;rw [sg];dsimp only [z,rebate,Y];omega
    have hc : emptyMass Grid.Q n D (base∪medium i) ≤ (digit s.hard.a t:ℝ) ∧
        -emptyMass Grid.Q n D (base∪medium i) ≤ -(digit s.hard.b t:ℝ) := by rwa [joined]
    have pos:=linear_ge (x:=(digit s.hard.a t:ℤ)) (y:=-(digit s.hard.b t:ℤ)) (c:=(if u then (z:ℤ) else -z))
      (by simpa using hc.1) (by simpa using hc.2)
    change _ ≤ (((Expr.get (jointIndex slot u) (j*(v/4))).scalar (env b s after c₁ c₂) count x + linear (if u then (z:ℤ) else -z) (digit s.hard.a t) (-(digit s.hard.b t:ℤ)) : ℤ):ℝ)
    rw [read,Int.cast_add]
    unfold physical at oldc ⊢;rw [eqw,joint_shift]
    cases u <;> simp [sign] at pos oldc ⊢ <;> linarith only [pos,oldc]

end
end LegendreP2.Joint.Packed
