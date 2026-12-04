import OppermannP2.HalfJointFirstClampedRefinedOrder

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open Finset LegendreP2 FiniteSieve
open LegendreP2.Joint (linear actual hits)
open LegendreP2.Joint.Packed (State amount view count bias intercept env regs previous
  jointIndex residual constant Expr oldPrice scalarTerm hold old_zero old_first old_second
  extra prefix₁ offer rule stop rebate update start coords coords_get start_cells)
open LegendreP2.Joint.Direct25 (Channels term fallback)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Greaves.First (prior bucket_disjoint)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open private half_fallback_sound from OppermannP2.HalfJointChannels
open private transition_data from LegendreP2.JointStreamFlow

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 1700000
set_option Elab.async false

local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

private theorem offer_sound {value : ℝ} (e : ℕ → ℕ → ℕ) (x cut : ℕ) {p q : Expr}
    (prev : value ≤ (p.scalar e count x : ℝ))
    (next : 4*x ≤ cut → value ≤ (q.scalar e count x : ℝ)) :
    value ≤ ((offer cut p q).scalar e count x : ℝ) := by
  simp only [offer,Expr.scalar]
  split_ifs with eligible
  · rw [Int.cast_min]
    exact le_min (next (by omega)) prev
  · exact prev

theorem rule_sound {n left d lane m i : ℕ} {A P B : Finset ℕ} {baseW afterW : Pair}
    {base before after : Table} {state : State} {c₁ c₂ : ℕ} {w : ℕ → ℝ}
    (cert : GroupCertificate Grid.Q top B (group i) 1)
    (pr : ∀q∈A∪P, q.Prime) (dis : Disjoint (A∪P) B)
    (hw : ∀q∈P, 0 ≤ w q ∧ w q ≤ (level (i+1):ℤ)-672)
    (wb : ∀q∈B, w q=(level (i+1):ℤ)-672)
    (old : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) A P w (level i)
      (channels state)) (baseOK : HardBounds Grid.Q n left top A base)
    (beforeOK : HardBounds Grid.Q n left top (A∪P) before)
    (afterOK : HardBounds Grid.Q n left top (A∪(P∪B)) after)
    (baseRead : base.pos (4*lane)=digit baseW.a (3182+lane) ∧
      base.neg (4*lane)= -(digit baseW.b (3182+lane):ℤ))
    (afterRead : after.pos (4*lane)=digit afterW.a (3182+lane) ∧
      after.neg (4*lane)= -(digit afterW.b (3182+lane):ℤ))
    (beforeRead : ∀ k, 4*k ≤ top → before.pos (4*k)=digit state.hard.a (3182+k) ∧
      before.neg (4*k)= -(digit state.hard.b (3182+k):ℤ))
    (h₁ : checkedMulDiv count state.hard.a ((group i).high 1) true=some c₁)
    (h₂ : checkedMulDiv count state.hard.a ((group i).high 2) true=some c₂)
    (pd : 0 < d) (live : 4*lane ≤ top) (anchor : (m+1)*level (i+1) ≤ 4*lane)
    (cap : d^128 ≤ 2^(4*lane)) (cop : ∀q∈A∪(P∪B), d.Coprime q) (hm : m ≤ 1) (up : Bool) :
    signed Grid.Q n left d (jointWeight n left A (P∪B) w
      (clampedAmount masterY (-672) m (4*lane))) up ≤
      ((rule (group i) m up).scalar (env baseW state afterW c₁ c₂) count (3182+lane) : ℝ) := by
  let v := level (i+1)
  let b := v-rebate
  let x := 3182+lane
  let a := amount m x
  let A₀ := intercept m
  let e := env baseW state afterW c₁ c₂
  let orig := fun u => Expr.get (jointIndex m u) 0
  let fb := fun (u : Bool) => if u then
      Expr.add (.hard (constant b) 0 1 0) (.hard (.sub (residual m) (constant b)) 4 5 0)
    else Expr.hard (.sub (.num 0) (residual m)) 4 5 0
  let value := fun u => signed Grid.Q n left d (jointWeight n left A (P∪B) w a) u
  have label : (group i).score=v := Joint.Packed.Refined.label i
  have vmin : 2048 ≤ v := level_mono (Nat.zero_le _)
  have vpos : 0 < v := by omega
  have bv : (b:ℤ)=(v:ℤ)-672 := by
    unfold b rebate
    exact Int.ofNat_sub (by omega)
  have bv_real : (b:ℝ)=(v:ℝ)-672 := by exact_mod_cast bv
  have hb : 0 ≤ (b:ℤ) := Int.natCast_nonneg _
  have a_eq : a=(A₀:ℤ)-(4*x:ℕ) := rfl
  have xtop : 4*x ≤ stop := by unfold x stop top at *; omega
  have abs_to_local (j : ℕ) : 4*x+j*v ≤ stop → 4*lane+j*v ≤ top := by
    unfold x stop top
    omega
  have xpositive : 0 < 4*x := by unfold x; omega
  have oldw (q : ℕ) (h : q∈P) : 0 ≤ w q ∧ w q ≤ (b:ℤ) := by
    simpa only [Int.cast_natCast, bv_real] using hw q h
  have neww (q : ℕ) (h : q∈P∪B) : 0 ≤ w q ∧ w q ≤ (b:ℤ) := by
    rcases mem_union.mp h with h|h
    · exact oldw q h
    · have same : w q=(b:ℝ) := by simpa only [bv_real,Int.cast_natCast] using wb q h
      rw [same,Int.cast_natCast]
      exact ⟨by positivity, le_rfl⟩
  have fb_eq (u : Bool) : (fb u).scalar e count x = fallback 1 a b base after (4*lane) u := by
    cases u <;> simp only [fb,ite_true,ite_false,Bool.false_eq_true,Expr.scalar,
      fallback,charge_unit,env,e,regs,constant,add_zero,zero_sub,Joint.Packed.residual,a,x,
      amount,baseRead.1,baseRead.2,afterRead.1,afterRead.2]
  have fallback_ok (u : Bool) : value u ≤ ((fb u).scalar e count x : ℝ) := by
    rw [fb_eq]
    simpa only [Nat.cast_one,one_mul] using half_fallback_sound hb (Nat.zero_lt_one) neww
      baseOK afterOK pd live cap cop u (a:=a)
  have aligned : 4∣v := Joint.Packed.Refined.aligned (i+1)
  have phy_order (j : ℕ) (hj : j≤2) (u : Bool) (parity : u=decide (Even j))
      (room : 4*x+j*v≤ stop)
      (corr : 0<((j+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(j+1)*v≤ stop) := by
    have bscore : ((group i).score:ℤ)-672=(b:ℤ) := by rw [label,bv]
    exact order_bound (base:=baseW) (after:=afterW) (c₁:=c₁) (c₂:=c₂) (j:=j)
      cert (bscore.symm ▸ hb) (label.symm ▸ aligned) pr dis (fun q h => (oldw q h).1)
      (fun q h => by simpa only [label] using wb q h)
      (label.symm ▸ level_mono (Nat.le_succ i)) old beforeOK beforeRead pd
      (label.symm ▸ anchor) cap cop hm hj u parity (label.symm ▸ abs_to_local j room)
      (fun h => by
        rw [bscore] at h
        exact label.symm ▸ abs_to_local (j+1) (corr h))
  have extra_eq (j : ℕ) (hj : j≤1)
      (corr : 0<((j+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(j+1)*v≤ stop) :
      (extra (residual m) b v j).scalar e count x =
        max 0 (((j+1:ℕ):ℤ)*(b:ℤ)-a)*addterm Grid.Q (group i)
          (before.pos (4*lane+(j+1)*v)) (j+1) := by
    have h := Joint.Packed.Stream.corrected_extra (i:=i) (x:=x) (m:=m) (j:=j) hj
      baseW state afterW h₁ h₂ corr
    change (extra (residual m) b v j).scalar e count x =
      max 0 (((j+1:ℕ):ℤ)*(b:ℤ)-a)*addterm Grid.Q (group i)
        (digit state.hard.a (x+(j+1)*(v/4))) (j+1) at h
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
  have pos0 (ok : 4*x≤ max (stop-v) (A₀-b)) :
      value true≤((Expr.add (orig true) (extra (residual m) b v 0)).scalar e count x:ℝ) := by
    have cor : 0<((0+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(0+1)*v≤ stop := by
      rw [a_eq]
      simp only [zero_add,Nat.cast_one,one_mul]
      omega
    have h := phy_order 0 (by decide) true (by decide) (by simpa using xtop) cor
    change _≤(((orig true).scalar e count x+(extra (residual m) b v 0).scalar e count x:ℤ):ℝ)
    rw [extra_eq 0 (by decide) cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,old_zero _ _ _ _ hm,
      hold,value,e,v,x,orig,label,bv] using h
  have neg1 (ok : 4*x≤ min (stop-v) (max (stop-2*v) (A₀-2*b))) :
      value false≤((Expr.add (prefix₁ (group i) m false) (extra (residual m) b v 1)).scalar e count x:ℝ) := by
    have cor : 0<((1+1:ℕ):ℤ)*(b:ℤ)-a → 4*x+(1+1)*v≤ stop := by
      rw [a_eq]
      simp only [Nat.cast_add,Nat.cast_one]
      omega
    have h := phy_order 1 (by decide) false (by decide) (by omega) cor
    change _≤(((prefix₁ (group i) m false).scalar e count x+(extra (residual m) b v 1).scalar e count x:ℤ):ℝ)
    rw [extra_eq 1 (by decide) cor]
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,one_ne_zero,ite_false,
      old_zero _ _ _ _ hm,old_first,prefix₁,Expr.scalar,label,hold,value,e,v,x,bv,scalar_term_eq] using h
  have pos2 (ok : 4*x≤ min (stop-2*v) (A₀-3*b)) :
      value true≤((Expr.add (prefix₁ (group i) m true)
        (.term ((group i).low 2) ((group i).high 2) (previous m true 2 v))).scalar e count x:ℝ) := by
    have sgn : ((2+1:ℕ):ℤ)*(b:ℤ)-a≤0 := by
      rw [a_eq]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      omega
    have h := phy_order 2 (by decide) true (by decide) (by omega) (by omega)
    rw [label,←bv,max_eq_left sgn,zero_mul,add_zero] at h
    simpa only [sum_range_succ,sum_range_zero,zero_add,term,ite_true,one_ne_zero,OfNat.ofNat_ne_zero,ite_false,
      old_zero _ _ _ _ hm,old_first,old_second,prefix₁,Expr.scalar,label,hold,value,e,v,x,scalar_term_eq] using h
  have active : ¬ x<((m+1)*(group i).score+3)/4 := by
    rw [label]
    change (m+1)*v ≤ 4*lane at anchor
    unfold x
    omega
  rw [affine_amount]
  unfold rule
  rw [Expr.scalar,ite_eq_right active]
  cases up
  · simp only [Bool.false_eq_true,ite_false,label]
    exact offer_sound e x _ (fallback_ok false) neg1
  · simp only [ite_true,label]
    exact offer_sound e x _ (offer_sound e x _ (fallback_ok true) pos0) pos2

open LegendreP2.Joint.Packed (base)
open LegendreP2.Joint.Packed.Stream (medium block charge joined medium_succ medium_zero
  charge_old charge_block charge_bounds)
open LegendreP2.Joint.Packed.Refined (stream_level)

private theorem weight_same (n left i : ℕ) (a : ℝ) :
    jointWeight n left base (medium i) (charge (i+1)) a =
      jointWeight n left base (medium i) (charge i) a := by
  funext m
  unfold jointWeight
  apply congrArg (fun z => HalfGreaves.Recurrence.hardWeight n left base m*z)
  let t := hits (medium i) m
  have eq : (∑ q ∈ t,charge (i+1) q) = ∑ q ∈ t,charge i q :=
    sum_congr rfl (fun q h => charge_old (mem_filter.mp h).1)
  unfold actual
  change (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge (i+1) q else 0)=
    (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge i q else 0)
  rw [eq]

private theorem count_live {lane : ℕ} (live : 4*lane ≤ top) : 3182+lane < count := by
  unfold top at live
  unfold count
  omega

/-- Replay the already-certified packed transitions on either translated
half tent, using the corrected finite prime estimate for the analytic groups. -/
theorem state_sound (root : ThetaRoot) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore low hi n) (left : ℕ) {states : ℕ → State}
    (init : start baseWord = some (states 0)) {i : ℕ} (bound : i ≤ 351)
    (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1))) :
    ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) base (medium i)
      (charge i) (level i) (channels (states i)) := by
  have baseOK : HardBounds Grid.Q n left top base (hardAt 0) :=
    hard_sound root large row left (i:=0) (by decide)
  induction i with
  | zero =>
    have seedBounds := clamped_start (Y:=masterY) (-672) base (charge 0) (level 0) baseOK
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    have read := seed_read live
    have value := start_cells init m mcap up (3182+lane) (count_live live)
    have stored : channels (states 0) m (4*lane) up = view ((states 0).word m up) (3182+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    rw [stored,value,←read.1,←read.2,←affine_amount]
    have hard_zero : hardAt 0 = seed := rfl
    simpa only [medium_zero,hard_zero] using seedBounds d _ m pos live mcap anchor cap
      (fun p hp => cop p (by simpa only [medium_zero] using hp)) up
  | succ i ih =>
    have earlier : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)) :=
      fun j hj => steps j (by omega)
    have old := ih (by omega) earlier
    have old' : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) base (medium i)
        (charge (i+1)) (level i) (channels (states i)) := by
      intro d s m grid dp live mcap anchor cap cop u
      rw [weight_same]
      exact old d s m grid dp live mcap anchor cap cop u
    obtain ⟨c₁,c₂,_,h₁,h₂,columns⟩ := transition_data (i:=i) (steps i (by omega))
    have beforeOK : HardBounds Grid.Q n left top (base∪medium i) (hardAt i) := by
      rw [joined,stream_level]
      exact hard_sound root large row left (i:=i) (by omega)
    have afterOK : HardBounds Grid.Q n left top (base∪(medium i∪block i)) (hardAt (i+1)) := by
      rw [medium_succ, joined, stream_level]
      exact hard_sound root large row left bound
    have cert : GroupCertificate Grid.Q top (block i) (group i) 1 := by
      simpa only [block,stream_level] using group_certificate root (i:=i) (by omega)
    have dis : Disjoint (base∪medium i) (block i) := by
      rw [joined,block]
      exact bucket_disjoint.symm
    have beforeRead (k : ℕ) (live : 4*k ≤ top) := hard_read init earlier live
    have oldWeight (q : ℕ) (hq : q∈medium i) : 0 ≤ charge (i+1) q ∧
        charge (i+1) q ≤ (level (i+1):ℤ)-672 := by
      have newmem : q ∈ medium (i+1) := by rw [← medium_succ]; exact mem_union_left _ hq
      have h := charge_bounds newmem
      have vmin : 2048 ≤ level (i+1) := level_mono (Nat.zero_le _)
      exact ⟨h.1, by simpa only [rebate,stream_level,Nat.cast_sub (by omega : 672 ≤ level (i+1)),
        Int.cast_natCast,Nat.cast_ofNat] using h.2.2⟩
    have newWeight (q : ℕ) (hq : q∈block i) : charge (i+1) q=(level (i+1):ℤ)-672 := by
      have vmin : 2048 ≤ level (i+1) := level_mono (Nat.zero_le _)
      simpa only [rebate,stream_level,Nat.cast_sub (by omega : 672 ≤ level (i+1)),Int.cast_natCast,Nat.cast_ofNat]
        using charge_block hq
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    rw [← medium_succ] at cop ⊢
    have stored : channels (states (i+1)) m (4*lane) up =
        view ((states (i+1)).word m up) (3182+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    have words := Expr.run_get _ _ (count_live live) (coords_get (count_live live)) (columns m mcap up)
    rw [stored,words]
    apply rule_sound cert (fun q h => (Nat.mem_primesBelow.mp ((joined i) ▸ h)).2)
      dis oldWeight newWeight old' baseOK beforeOK afterOK
      (seed_read live) (hard_read init steps live) beforeRead h₁ h₂ pos live anchor cap cop mcap up

end
end OppermannP2.HalfJoint.FirstClamped.Refined
