import OppermannP2.HalfJointImplicitOrder
import OppermannP2.HalfJointFirstClampedRefinedRule
import Batteries.Tactic.OpenPrivate

/-! The packed rule bounds each signed residual on either physical half
window after applying the actual subscribed prime block. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Finset LegendreP2 FiniteSieve Joint.Packed
open LegendreP2.Joint (linear actual hits)
open LegendreP2.Joint.Direct25 (term fallback)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)
open LegendreP2.Greaves (GroupCertificate)
open OppermannP2.HalfJoint.FirstClamped.Refined (scalar_term_eq)
open private half_fallback_sound from OppermannP2.HalfJointChannels

noncomputable section

set_option maxRecDepth 35000
set_option maxHeartbeats 2000000
set_option Elab.async false

private def hold (e : ℕ→ℕ→ℕ) (x m : ℕ) (u : Bool) :=
  (Expr.get (jointIndex m u) 0).scalar e Family.count x

private theorem old_zero (e : ℕ→ℕ→ℕ) (x m v : ℕ) (hm : m≤1) (u : Bool) :
    oldPrice e x m v u 0=hold e x m u := by
  simp [oldPrice,hold,Family.previous,FiniteSieve.flip,hm]

private theorem old_first (e : ℕ→ℕ→ℕ) (x m v : ℕ) (u : Bool) :
    oldPrice e x m v u 1=(Family.previous m (!u) 1 v).scalar e Family.count x := by
  simp [oldPrice,FiniteSieve.flip]

private theorem old_second (e : ℕ→ℕ→ℕ) (x m v : ℕ) (u : Bool) :
    oldPrice e x m v u 2=(Family.previous m u 2 v).scalar e Family.count x := by
  simp [oldPrice,FiniteSieve.flip]

private theorem offer_sound {value : ℝ} (e : ℕ→ℕ→ℕ) (x cut : ℕ) {p q : Expr}
    (prev : value ≤ (p.scalar e Family.count x : ℝ))
    (next : 4*x ≤ cut → value ≤ (q.scalar e Family.count x : ℝ)) :
    value ≤ ((offer cut p q).scalar e Family.count x : ℝ) := by
  simp only [offer,Expr.scalar]
  split_ifs with eligible
  · rw [Int.cast_min]
    exact le_min (next (by omega)) prev
  · exact prev

private theorem addterm_pos (g : Group) (n j : ℕ) :
    addterm Grid.Q g (n:ℤ) j=(((n*g.high j+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [addterm,ite_eq_left (Int.natCast_nonneg n),ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num
  omega

private theorem extra_scalar {g : Group} {v x m j : ℕ} (score : g.score=v)
    (jj : j≤1) (aligned : 4∣v) (b : Pair) (s : State) (after : Pair)
    {c₁ c₂ : ℕ} (h₁ : checkedMulDiv Family.count s.hard.a (g.high 1) true=some c₁)
    (h₂ : checkedMulDiv Family.count s.hard.a (g.high 2) true=some c₂)
    (room : (0<((j+1:ℕ):ℤ)*(v-Family.rebate:ℕ)-Family.amount m x) →
      4*x+(j+1)*v≤Family.stop) :
    let t := x+(j+1)*(v/4)
    let c := ((j+1:ℕ):ℤ)*(v-Family.rebate:ℕ)-Family.amount m x
    (extra (Family.residual m) (v-Family.rebate) v j).scalar (env b s after c₁ c₂) Family.count x =
      max 0 c*addterm Grid.Q g (digit s.hard.a t:ℤ) (j+1) := by
  subst v
  let v := g.score
  let t := x+(j+1)*(v/4)
  let c := ((j+1:ℕ):ℤ)*(v-Family.rebate:ℕ)-Family.amount m x
  change linear (((j+1)*(v-Family.rebate):ℕ)-(Family.amount m x:ℤ))
      (env b s after c₁ c₂ (10+j) t) (-(env b s after c₁ c₂ 12 t:ℤ)) = max 0 c * _
  rw [Nat.cast_mul]
  change linear c _ _=max 0 c*addterm Grid.Q g (digit s.hard.a t:ℤ) (j+1)
  by_cases hp : 0<c
  · have gr := room hp
    have same : 4*t=4*x+(j+1)*v := by
      dsimp [t]
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 4 (j+1),Nat.mul_assoc,Nat.mul_div_cancel' aligned]
    have ht : t<Family.count := by
      change 4*x+(j+1)*v≤30639 at gr
      change t<7660
      omega
    rw [linear,ite_eq_left hp.le,max_eq_right hp.le,addterm_pos]
    apply congrArg (fun k : ℤ=>c*k)
    interval_cases j
    · change ((digit c₁ t:ℕ):ℤ)=_
      exact congrArg (fun a : ℕ=>(a:ℤ)) (SimdWords.checkedMulDiv_get h₁ ht)
    · change ((digit c₂ t:ℕ):ℤ)=_
      exact congrArg (fun a : ℕ=>(a:ℤ)) (SimdWords.checkedMulDiv_get h₂ ht)
  · rw [max_eq_left (le_of_not_gt hp),zero_mul]
    have zero : env b s after c₁ c₂ 12 t=0 := by simp [env,regs,digit,SimdWords.width]
    rw [zero]
    by_cases eq : c=0
    · simp [eq,linear]
    · simp [linear,show ¬0≤c by omega]

theorem rule_sound (G : Geometry) {n left d lane m i : ℕ} {A P B : Finset ℕ} {baseW afterW : Pair}
    {base before after : Table} {state : State} {c₁ c₂ : ℕ} {w : ℕ → ℝ}
    (cert : GroupCertificate Grid.Q G.top B (group i) 1)
    (pr : ∀q∈A∪P, q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P, 0 ≤ w q ∧ w q ≤ (level (i+1):ℤ)-752)
    (wb : ∀q∈B, w q=(level (i+1):ℤ)-752)
    (old : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-752) A P w (level i)
      (channels G state)) (baseOK : HardBounds Grid.Q n left G.top A base)
    (beforeOK : HardBounds Grid.Q n left G.top (A∪P) before)
    (afterOK : HardBounds Grid.Q n left G.top (A∪(P∪B)) after)
    (baseRead : base.pos (4*lane)=digit baseW.a (G.offset+lane) ∧
      base.neg (4*lane)= -(digit baseW.b (G.offset+lane):ℤ))
    (afterRead : after.pos (4*lane)=digit afterW.a (G.offset+lane) ∧
      after.neg (4*lane)= -(digit afterW.b (G.offset+lane):ℤ))
    (beforeRead : ∀ k, 4*k ≤ G.top → before.pos (4*k)=digit state.hard.a (G.offset+k) ∧
      before.neg (4*k)= -(digit state.hard.b (G.offset+k):ℤ))
    (h₁ : checkedMulDiv Family.count state.hard.a ((group i).high 1) true=some c₁)
    (h₂ : checkedMulDiv Family.count state.hard.a ((group i).high 2) true=some c₂)
    (pd : 0 < d) (live : 4*lane ≤ G.top) (anchor : (m+1)*level (i+1) ≤ 4*lane)
    (cap : d^128 ≤ 2^(4*lane)) (cop : ∀q∈A∪(P∪B), d.Coprime q) (hm : m ≤ 1) (up : Bool) :
    signed Grid.Q n left d (jointWeight n left A (P∪B) w
      (clampedAmount G.masterY (-752) m (4*lane))) up ≤
      ((Family.rule (group i) m up).scalar (env baseW state afterW c₁ c₂) Family.count (G.offset+lane) : ℝ) := by
  let v := level (i+1)
  let b := v-Family.rebate
  let x := G.offset+lane
  let a := Family.amount m x
  let A₀ := Family.intercept m
  let e := env baseW state afterW c₁ c₂
  let orig := fun u => Expr.get (jointIndex m u) 0
  let fb := fun (u : Bool) => if u then
      Expr.add (.hard (constant b) 0 1 0) (.hard (.sub (Family.residual m) (constant b)) 4 5 0)
    else Expr.hard (.sub (.num 0) (Family.residual m)) 4 5 0
  let value := fun u => signed Grid.Q n left d (jointWeight n left A (P∪B) w a) u
  have label : (group i).score=v := group_score i
  have vmin : 1920 ≤ v := level_mono (Nat.zero_le _)
  have bv : (b:ℤ)=(v:ℤ)-752 := by
    unfold b Family.rebate
    exact Int.ofNat_sub (by change 752 ≤ v; omega)
  have bv_real : (b:ℝ)=(v:ℝ)-752 := by exact_mod_cast bv
  have hb : 0 ≤ (b:ℤ) := Int.natCast_nonneg _
  have a_eq : a=(A₀:ℤ)-(4*x:ℕ) := rfl
  have xtop : 4*x ≤ Family.stop := by
    have h := (G.absolute_room lane 0).mpr (by simpa using live)
    simpa only [add_zero] using h
  have abs_to_local (j : ℕ) : 4*x+j*v ≤ Family.stop → 4*lane+j*v ≤ G.top :=
    (G.absolute_room lane (j*v)).mp
  have xpositive : 0<4*x := by
    change (m+1)*v ≤ 4*lane at anchor
    have piece : v≤(m+1)*v := by
      rw [Nat.add_mul,one_mul]
      omega
    unfold x
    omega
  have oldw (q : ℕ) (h : q∈P) : 0 ≤ w q ∧ w q ≤ (b:ℤ) := by
    simpa only [Int.cast_natCast, bv_real] using hw q h
  have neww (q : ℕ) (h : q∈P∪B) : 0 ≤ w q ∧ w q ≤ (b:ℤ) := by
    rcases mem_union.mp h with h|h
    · exact oldw q h
    · have same : w q=(b:ℝ) := by simpa only [bv_real,Int.cast_natCast] using wb q h
      rw [same,Int.cast_natCast]
      exact ⟨by positivity, le_rfl⟩
  have fb_eq (u : Bool) : (fb u).scalar e Family.count x = fallback 1 a b base after (4*lane) u := by
    cases u <;> simp only [fb,ite_true,ite_false,Bool.false_eq_true,Expr.scalar,
      fallback,charge_unit,env,e,regs,constant,add_zero,zero_sub,Family.residual,a,x,
      Family.amount,baseRead.1,baseRead.2,afterRead.1,afterRead.2]
  have fallback_ok (u : Bool) : value u ≤ ((fb u).scalar e Family.count x : ℝ) := by
    rw [fb_eq]
    simpa only [Nat.cast_one,one_mul] using half_fallback_sound hb (Nat.zero_lt_one) neww
      baseOK afterOK pd live cap cop u (a:=a)
  have aligned : 4∣v := level_aligned (i+1)
  have phy_order (j : ℕ) (hj : j≤2) (u : Bool) (parity : u=decide (Even j))
      (room : 4*x+j*v≤ Family.stop)
      (corr : 0<((j+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(j+1)*v≤ Family.stop) := by
    have bscore : ((group i).score:ℤ)-752=(b:ℤ) := by rw [label,bv]
    exact order_bound G (base:=baseW) (after:=afterW) (c₁:=c₁) (c₂:=c₂) (j:=j)
      cert (bscore.symm ▸ hb) (label.symm ▸ aligned) pr dis (fun q h => (oldw q h).1)
      (fun q h => by simpa only [label] using wb q h)
      (label.symm ▸ level_mono (Nat.le_succ i)) old beforeOK beforeRead pd
      (label.symm ▸ anchor) cap cop hm hj u parity (label.symm ▸ abs_to_local j room)
      (fun h => by
        rw [bscore] at h
        exact label.symm ▸ abs_to_local (j+1) (corr h))
  have extra_eq (j : ℕ) (hj : j≤1)
      (corr : 0<((j+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(j+1)*v≤ Family.stop) :
      (extra (Family.residual m) b v j).scalar e Family.count x =
        max 0 (((j+1:ℕ):ℤ)*(b:ℤ)-a)*addterm Grid.Q (group i)
          (before.pos (4*lane+(j+1)*v)) (j+1) := by
    have h := extra_scalar (x:=x) (m:=m) (j:=j) label hj aligned
      baseW state afterW h₁ h₂ corr
    rw [h]
    by_cases active : 0<((j+1:ℕ):ℤ)*(b:ℤ)-a
    · have room := abs_to_local (j+1) (corr active)
      have eq : 4*(lane+(j+1)*(v/4))=4*lane+(j+1)*v := by
        obtain ⟨z,hz⟩ := aligned
        rw [hz,Nat.mul_div_cancel_left _ (by decide)]
        ring
      have read := (beforeRead (lane+(j+1)*(v/4)) (eq.symm ▸ room)).1
      rw [eq,← Nat.add_assoc] at read
      rw [← read]
    · rw [max_eq_left (le_of_not_gt active),zero_mul,zero_mul]
  have pos0 (ok : 4*x≤ max (Family.stop-v) (A₀-b)) :
      value true≤((Expr.add (orig true) (extra (Family.residual m) b v 0)).scalar e Family.count x:ℝ) := by
    have cor : 0<((0+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(0+1)*v≤ Family.stop := by
      rw [a_eq]
      simp only [zero_add,Nat.cast_one,one_mul]
      omega
    have h := phy_order 0 (by decide) true (by decide) (by simpa using xtop) cor
    change _≤(((orig true).scalar e Family.count x+(extra (Family.residual m) b v 0).scalar e Family.count x:ℤ):ℝ)
    rw [extra_eq 0 (by decide) cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,old_zero _ _ _ _ hm,
      hold,value,e,v,x,orig,label,bv] using h
  have neg1 (ok : 4*x≤ min (Family.stop-v) (max (Family.stop-2*v) (A₀-2*b))) :
      value false≤((Expr.add (Family.prefix₁ (group i) m false) (extra (Family.residual m) b v 1)).scalar e Family.count x:ℝ) := by
    have cor : 0<((1+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(1+1)*v≤ Family.stop := by
      rw [a_eq]
      simp only [Nat.cast_add,Nat.cast_one]
      omega
    have h := phy_order 1 (by decide) false (by decide) (by omega) cor
    change _≤(((Family.prefix₁ (group i) m false).scalar e Family.count x+(extra (Family.residual m) b v 1).scalar e Family.count x:ℤ):ℝ)
    rw [extra_eq 1 (by decide) cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,one_ne_zero,ite_false,
      old_zero _ _ _ _ hm,old_first,Family.prefix₁,Expr.scalar,label,hold,value,e,v,x,bv,scalar_term_eq] using h
  have pos2 (ok : 4*x≤ min (Family.stop-2*v) (A₀-3*b)) :
      value true≤((Expr.add (Family.prefix₁ (group i) m true)
        (.term ((group i).low 2) ((group i).high 2) (Family.previous m true 2 v))).scalar e Family.count x:ℝ) := by
    have sgn : ((2+1:ℕ):ℤ)*(b:ℤ)-a≤0 := by
      rw [a_eq]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      omega
    have h := phy_order 2 (by decide) true (by decide) (by omega) (by omega)
    rw [label,←bv,max_eq_left sgn,zero_mul,add_zero] at h
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,one_ne_zero,OfNat.ofNat_ne_zero,ite_false,
      old_zero _ _ _ _ hm,old_first,old_second,Family.prefix₁,Expr.scalar,label,hold,value,e,v,x,scalar_term_eq] using h
  have active : ¬ x<((m+1)*(group i).score+3)/4 := by
    rw [label]
    change (m+1)*v ≤ 4*lane at anchor
    unfold x
    omega
  rw [G.affine_amount]
  unfold Family.rule
  rw [Expr.scalar,ite_eq_right active]
  cases up
  · simp only [Bool.false_eq_true,ite_false,label]
    exact offer_sound e x _ (fallback_ok false) neg1
  · simp only [ite_true,label]
    exact offer_sound e x _ (offer_sound e x _ (fallback_ok true) pos0) pos2


#print axioms rule_sound

end
end OppermannP2.HalfJoint.ImplicitJoint
