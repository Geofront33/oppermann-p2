import OppermannP2.HalfTerminalQuadraticRebatedAdvance
import OppermannP2.HalfTerminalQuadraticPackedUnitTruncation

/-! Checked packed truncation candidates and branch runs for rebated stages. -/

namespace OppermannP2.HalfTerminalQuadratic.RebatedPackedRuns

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (digit mix_get)
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (bias view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get fastShared_get unitValue)
open PackedProgram (slot)
open PackedUnitTruncation (accumulated accumulated_terms)
open private foldMin_le_member foldMin_le_start from OppermannP2.HalfTerminalQuadraticStepCheck

set_option Elab.async false
set_option maxRecDepth 35000

structure Context where
  trim : ℕ
  initial : Bool
  level : ℕ
  previousWeight : ℕ
  hitCap : ℕ
  group : Group
  old : TerminalWords
  base : Table

def Context.next (ctx : Context) : TerminalWords :=
  Rebate.advanceLocal ctx.trim ctx.old ctx.base ctx.initial Grid.Q ctx.level ctx.previousWeight ctx.hitCap ctx.group

def Context.read (ctx : Context) (m s : ℕ) (up : Bool) : ℤ :=
  Rebate.childAt ctx.trim ctx.old ctx.base ctx.initial ctx.previousWeight s m up

/-- Test layer count, parity, live addresses and the correction at the right end. -/
def truncationCheck (ctx : Context) (m j last : ℕ) (up : Bool) : Bool :=
  decide (j ≤ stageDegree ctx.group last ∧ legal up j ctx.group.size ∧
    (j<ctx.group.size → ((j+1:ℕ):ℤ)*(ctx.group.score-2*ctx.trim:ℕ) ≤ Rebate.residual ctx.trim last m))

private theorem truncation_sound {ctx : Context} {m j s last : ℕ} {up : Bool}
    (ordered : s ≤ last) (checked : truncationCheck ctx m j last up=true) :
    Rebate.truncationAvailable ctx.trim ctx.group s m j up ∧ Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group=0 := by
  obtain ⟨inDegree,parity,cost⟩ := of_decide_eq_true checked
  have remaining : (terminalHigh-last)/ctx.group.score ≤ (terminalHigh-s)/ctx.group.score :=
    Nat.div_le_div_right (Nat.sub_le_sub_left ordered terminalHigh)
  have depthHere : j ≤ stageDegree ctx.group s :=
    inDegree.trans (min_le_min le_rfl (min_le_min le_rfl remaining))
  have residual : Rebate.residual ctx.trim last m ≤ Rebate.residual ctx.trim s m := by
    unfold Rebate.residual
    omega
  have noCharge (small : j<ctx.group.size) := (cost small).trans residual
  refine ⟨⟨depthHere,parity,fun small exceeds => (not_lt_of_ge (noCharge small) exceeds).elim⟩,?_⟩
  unfold Rebate.correction
  split
  · rename_i small
    rw [max_eq_left (sub_nonpos.mpr (noCharge small)),zero_mul]
  · rfl

private theorem truncation_le {ctx : Context} {m j s : ℕ} {up : Bool}
    (valid : Rebate.truncationAvailable ctx.trim ctx.group s m j up) :
    ctx.next.marks m s up ≤ Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial up Grid.Q
      ctx.previousWeight s m j ctx.group (Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group) := by
  have localBound : Rebate.localMark ctx.trim ctx.old ctx.base
      ⟨fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1,
        fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2⟩
      ctx.initial up Grid.Q ctx.level ctx.previousWeight s m ctx.hitCap ctx.group ≤
        Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial up Grid.Q ctx.previousWeight s m j ctx.group
          (Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group) := by
    apply foldMin_le_member
    apply List.mem_append_left
    unfold Rebate.truncationOffers
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le valid.1),decide_eq_true valid⟩,rfl⟩
  cases m with
  | zero => exact localBound
  | succ m => exact (min_le_left _ _).trans localBound

theorem packed_truncation_bound {ctx : Context} {regs : ℕ → ℕ} {n m j s last word : ℕ} {up : Bool}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (space : s+j*ctx.group.score<n)
    (ordered : s ≤ last) (checked : truncationCheck ctx m j last up=true)
    (reads : ∀ k ≤ j,∀ t<n, view (regs (slot (m+k) (flip up k))) t=ctx.read (m+k) t (flip up k))
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs (accumulated ctx.group up m j)=some word) :
    ctx.next.marks m s up ≤ view word s := by
  obtain ⟨valid,correction⟩ := truncation_sound ordered checked
  have live : s<n := (Nat.le_add_right s _).trans_lt space
  have terms (k : ℕ) (hk : k ≤ j) :
      (digit (regs (slot (m+k) (flip up k))) (s+k*ctx.group.score):ℤ)-bias =
        ctx.read (m+k) (s+k*ctx.group.score) (flip up k) := by
    exact reads k hk _ ((Nat.add_le_add_left (Nat.mul_le_mul_right ctx.group.score hk) s).trans_lt space)
  rw [PackedCache.evaluateShared_eq] at evaluated
  have coordinateRead (t : ℕ) (inside : t<n) : view (regs 20) t=t := by
    rw [coordinates]
    exact coords_get (inside.trans_le countOK)
  have result := (fastShared_get regs _ countOK live (coordinateRead s live) evaluated).trans (accumulated_terms terms space)
  have value : view word s=Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial up Grid.Q ctx.previousWeight s m j
      ctx.group (Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group) :=
    by simpa only [Rebate.truncated,correction,add_zero,Context.read] using result
  rw [value]
  exact truncation_le valid

private theorem packed_value {regs : ℕ → ℕ} {n s word : ℕ} {expr : LegendreP2.Joint.Packed.Expr}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (live : s<n)
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs expr=some word) :
    view word s=unitValue (fun k i => digit (regs k) i) n s expr := by
  rw [PackedCache.evaluateShared_eq] at evaluated
  have coordinate : view (regs 20) s=s := by rw [coordinates]; exact coords_get (live.trans_le countOK)
  exact fastShared_get regs expr countOK live coordinate evaluated

def fallbackExpr (ctx : Context) (m : ℕ) (up : Bool) : LegendreP2.Joint.Packed.Expr :=
  let a := LegendreP2.Joint.Packed.Expr.sub (.num (33537-(ctx.trim:ℤ)+2*ctx.trim*m)) .coord
  let b := LegendreP2.Joint.Packed.Expr.num (ctx.group.score-2*ctx.trim:ℕ)
  if up then .add (.hard b 0 1 0) (.hard (.sub a b) 2 3 0)
  else .hard (.sub (.num 0) a) 2 3 0

theorem packed_fallback_bound {ctx : Context} {regs : ℕ → ℕ} {n m s word : ℕ} {up : Bool}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (live : s<n)
    (base : (digit (regs 0) s:ℤ)=ctx.base.pos s)
    (positive : (digit (regs 2) s:ℤ)= (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1)
    (negative : -(digit (regs 3) s:ℤ)= (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2)
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs (fallbackExpr ctx m up)=some word) :
    ctx.next.marks m s up ≤ view word s := by
  let updated : Table := ⟨fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1,
    fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2⟩
  have b_nonneg : 0 ≤ ((ctx.group.score-2*ctx.trim:ℕ):ℤ) := Int.natCast_nonneg _
  have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s=Rebate.residual ctx.trim s m := by
    unfold Rebate.residual
    ring
  have computed := packed_value countOK coordinates live evaluated
  have exactValue : view word s=Rebate.fallbackAt ctx.trim ctx.base updated s m (ctx.group.score-2*ctx.trim) up := by
    rw [computed]
    cases up
    · simp only [fallbackExpr,Rebate.fallbackAt,Bool.false_eq_true,ite_false,unitValue,Nat.add_zero,
        residual,zero_sub,positive,negative,updated]
    · simp only [fallbackExpr,Rebate.fallbackAt,ite_true,unitValue,Nat.add_zero,residual,base,positive,negative,updated]
      rw [linear,ite_eq_left b_nonneg]
  rw [exactValue]
  have localBound : Rebate.localMark ctx.trim ctx.old ctx.base updated ctx.initial up Grid.Q
      ctx.level ctx.previousWeight s m ctx.hitCap ctx.group ≤
        Rebate.fallbackAt ctx.trim ctx.base updated s m (ctx.group.score-2*ctx.trim) up :=
    foldMin_le_start _ _
  cases m with
  | zero => exact localBound
  | succ m => exact (min_le_left _ _).trans localBound

def neighborExpr (ctx : Context) (previousRegister : ℕ) (up : Bool) : LegendreP2.Joint.Packed.Expr :=
  let drift : ℤ := 2*ctx.trim
  .add (.get previousRegister 0) (.hard (.num (if up then drift else -drift)) 2 3 0)

theorem packed_neighbor_bound {ctx : Context} {regs : ℕ → ℕ} {n m s column word : ℕ} {up : Bool}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (live : s<n)
    (earlier : ctx.next.marks m s up ≤ view (regs column) s)
    (positive : (digit (regs 2) s:ℤ)= (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1)
    (negative : -(digit (regs 3) s:ℤ)= (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2)
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs (neighborExpr ctx column up)=some word) :
    ctx.next.marks (m+1) s up ≤ view word s := by
  let updated : Table := ⟨fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1,
    fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2⟩
  have computed := packed_value countOK coordinates live evaluated
  have exactValue : view word s=Rebate.neighborAt ctx.trim updated s (view (regs column) s) up := by
    rw [computed]
    simp only [neighborExpr,Rebate.neighborAt,unitValue,Nat.add_zero,ite_eq_left live,
      view,positive,negative,updated]
  rw [exactValue]
  have neighbor : ctx.next.marks (m+1) s up ≤ Rebate.neighborAt ctx.trim updated s (ctx.next.marks m s up) up :=
    min_le_right ..
  exact neighbor.trans (add_le_add_left earlier _)

def correctedZeroExpr (ctx : Context) (m previousRegister correctionRegister : ℕ) : LegendreP2.Joint.Packed.Expr :=
  let a := LegendreP2.Joint.Packed.Expr.sub (.num (33537-(ctx.trim:ℤ)+2*ctx.trim*m)) .coord
  let b := LegendreP2.Joint.Packed.Expr.num (ctx.group.score-2*ctx.trim:ℕ)
  .add (.get previousRegister 0) (.hard (.sub b a) correctionRegister 19 ctx.group.score)

def correctedZeroCheck (ctx : Context) (m first last : ℕ) : Bool :=
  decide (m<4 ∧ 0<ctx.group.size ∧ 0<ctx.group.score ∧ last+ctx.group.score ≤ terminalHigh ∧
    Rebate.residual ctx.trim first m ≤ (ctx.group.score-2*ctx.trim:ℕ))

theorem packed_correctedZero_bound {ctx : Context} {regs : ℕ → ℕ}
    {n m s first last previousRegister correctionRegister word : ℕ}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (live : s<n)
    (lower : first ≤ s) (upper : s ≤ last) (checked : correctedZeroCheck ctx m first last=true)
    (old : view (regs previousRegister) s=ctx.old.marks m s true)
    (correction : (digit (regs correctionRegister) (s+ctx.group.score):ℤ)=
      addterm Grid.Q ctx.group (ctx.old.hard.pos (s+ctx.group.score)) 1)
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs
      (correctedZeroExpr ctx m previousRegister correctionRegister)=some word) :
    ctx.next.marks m s true ≤ view word s := by
  obtain ⟨channel,nonempty,positive,room,early⟩ := of_decide_eq_true checked
  have fits : s+ctx.group.score ≤ terminalHigh := by omega
  have degree : 1 ≤ stageDegree ctx.group s :=
    le_min (by decide) (le_min nonempty ((Nat.le_div_iff_mul_le positive).mpr (by omega)))
  have available : Rebate.truncationAvailable ctx.trim ctx.group s m 0 true := by
    exact ⟨Nat.zero_le _,by simp [legal],fun _ _ => degree⟩
  have nonnegative : 0 ≤ ((ctx.group.score-2*ctx.trim:ℕ):ℤ)-Rebate.residual ctx.trim s m := by
    unfold Rebate.residual at early ⊢
    omega
  have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s=Rebate.residual ctx.trim s m := by
    unfold Rebate.residual
    ring
  have computed := packed_value countOK coordinates live evaluated
  have value : view word s=Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial true Grid.Q ctx.previousWeight s m 0
      ctx.group (Rebate.correction ctx.trim ctx.old Grid.Q s m 0 ctx.group) := by
    rw [computed]
    have previous : (digit (regs previousRegister) s:ℤ)-bias=ctx.old.marks m s true := old
    simp only [correctedZeroExpr,unitValue,Nat.add_zero,ite_eq_left live,residual,previous,linear,
      ite_eq_left nonnegative,correction,Rebate.truncated,Finset.sum_range_one,LegendreP2.Joint.Direct25.term,
      ite_true,Nat.zero_mul,show flip true 0=true by rfl,Rebate.childAt,ite_eq_left channel,Rebate.correction,
      ite_eq_left nonempty,Nat.zero_add,Nat.cast_one,one_mul,max_eq_right nonnegative]
  rw [value]
  exact truncation_le available

def noLayerExpr (ctx : Context) : LegendreP2.Joint.Packed.Expr :=
  .hard (.num (ctx.group.score-2*ctx.trim:ℕ)) 0 1 0

theorem packed_noLayer_bound {ctx : Context} {regs : ℕ → ℕ} {n m s word : ℕ}
    (countOK : n ≤ 34176) (coordinates : regs 20=coords) (live : s ≤ terminalHigh) (room : s<n)
    (nonempty : 0<ctx.group.size) (past : terminalHigh<s+ctx.group.score)
    (small : Rebate.residual ctx.trim s m ≤ (ctx.group.score-2*ctx.trim:ℕ))
    (base : (digit (regs 0) s:ℤ)=ctx.base.pos s)
    (evaluated : PackedCache.evaluateShared n (Simd.Cache.make n) regs (noLayerExpr ctx)=some word) :
    ctx.next.marks m s true ≤ view word s := by
  have quotient : (terminalHigh-s)/ctx.group.score=0 := Nat.div_eq_of_lt (by omega)
  have negative : (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2=0 := by
    change best Grid.Q terminalHigh ctx.group ctx.old.hard false s=0
    simp [best,nonempty.ne',quotient,scan]
  have zero : linear (Rebate.residual ctx.trim s m-(ctx.group.score-2*ctx.trim:ℕ))
      (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1 0=0 := by
    unfold linear
    split
    · rw [show Rebate.residual ctx.trim s m-(ctx.group.score-2*ctx.trim:ℕ)=0 by omega,zero_mul]
    · simp
  have fallback : Rebate.fallbackAt ctx.trim ctx.base
      ⟨fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1,
        fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2⟩ s m (ctx.group.score-2*ctx.trim) true=
      (ctx.group.score-2*ctx.trim:ℕ)*ctx.base.pos s := by
    simp only [Rebate.fallbackAt,ite_true,negative,zero,add_zero]
  have localBound : Rebate.localMark ctx.trim ctx.old ctx.base
      ⟨fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).1,
        fun _ => (hardAt Grid.Q ctx.hitCap ctx.group ctx.old.hard s).2⟩
      ctx.initial true Grid.Q ctx.level ctx.previousWeight s m ctx.hitCap ctx.group ≤
      (ctx.group.score-2*ctx.trim:ℕ)*ctx.base.pos s := by
    rw [←fallback]
    exact foldMin_le_start _ _
  rw [PackedCache.evaluateShared_eq] at evaluated
  have coord : view (regs 20) s=s := by rw [coordinates]; exact coords_get (room.trans_le countOK)
  have value := fastShared_get regs _ countOK room coord evaluated
  have nonnegative : 0 ≤ ((ctx.group.score-2*ctx.trim:ℕ):ℤ) := Int.natCast_nonneg _
  simp only [noLayerExpr,unitValue,Nat.add_zero,base,linear,ite_eq_left nonnegative] at value
  rw [value]
  cases m with
  | zero => exact localBound
  | succ m => exact (min_le_left _ _).trans localBound

structure Run where
  first : ℕ
  stop : ℕ
  word : ℕ

def contiguous (stop : ℕ) : ℕ → List Run → Bool
  | start, [] => decide (start=stop)
  | start, run::rest => decide (run.first=start ∧ start<run.stop) && contiguous stop run.stop rest

def assemble (outside : ℕ) : List Run → ℕ
  | [] => outside
  | run::rest => Simd.Cache.blend run.stop run.word (assemble outside rest)

theorem assembled_bound {actual : ℕ → ℤ} {runs : List Run} {start stop s out outside : ℕ}
    (geometry : contiguous stop start runs=true) (first : start ≤ s) (last : s<stop)
    (words : ∀ run ∈ runs,∀ t,run.first ≤ t → t<run.stop → actual t ≤ view run.word t)
    (result : assemble outside runs=out) : actual s ≤ view out s := by
  subst out
  induction runs generalizing start with
  | nil =>
    have same : start=stop := of_decide_eq_true geometry
    omega
  | cons run rest tail =>
    simp only [contiguous,Bool.and_eq_true,decide_eq_true_eq] at geometry
    by_cases before : s<run.stop
    · simp only [assemble,view,Simd.Cache.blend_eq,mix_get,ite_eq_left before]
      exact words run (List.mem_cons_self ..) s (geometry.1.1.trans_le first) before
    · simp only [assemble,view,Simd.Cache.blend_eq,mix_get,ite_eq_right before]
      exact tail geometry.2 (by omega) (fun q used => words q (List.mem_cons_of_mem _ used))

/-- Resolve each recipe through a shared word table after checking the run endpoints. -/
def materialize (lookup : ℕ → Option ℕ) (verify : ℕ → ℕ → ℕ → Bool) (stop : ℕ) :
    ℕ → List (ℕ × ℕ) → Option (List Run)
  | start, [] => if start=stop then some [] else none
  | start, (cut,recipe)::rest =>
    if decide (start<cut) && verify start cut recipe then
      match lookup recipe,materialize lookup verify stop cut rest with
      | some word,some tail => some (⟨start,cut,word⟩::tail)
      | _,_ => none
    else none

private theorem materialized_properties {lookup : ℕ → Option ℕ} {verify : ℕ → ℕ → ℕ → Bool}
    {stop start : ℕ} {plan : List (ℕ × ℕ)} {runs : List Run}
    (resolved : materialize lookup verify stop start plan=some runs) :
    contiguous stop start runs=true ∧ ∀ run ∈ runs, ∃ recipe,
      lookup recipe=some run.word ∧ verify run.first run.stop recipe=true := by
  induction plan generalizing start runs with
  | nil =>
    by_cases eq : start=stop
    · simp only [materialize,ite_eq_left eq,Option.some.injEq] at resolved
      subst runs
      simp [contiguous,eq]
    · simp only [materialize,ite_eq_right eq,reduceCtorEq] at resolved
  | cons hint rest ih =>
    obtain ⟨cut,recipe⟩ := hint
    by_cases test : (decide (start<cut) && verify start cut recipe)=true
    · cases found : lookup recipe with
      | none => simp [materialize,test,found] at resolved
      | some word =>
        cases parsed : materialize lookup verify stop cut rest with
        | none => simp [materialize,test,found,parsed] at resolved
        | some tail =>
          simp [materialize,test,found,parsed] at resolved
          subst runs
          obtain ⟨geometry,good⟩ := ih parsed
          have accepts : start<cut ∧ verify start cut recipe=true := by
            simpa only [Bool.and_eq_true,decide_eq_true_eq] using test
          refine ⟨?_,?_⟩
          · simp [contiguous,geometry,accepts.1]
          · intro run used
            rcases List.mem_cons.mp used with rfl | later
            · exact ⟨recipe,found,accepts.2⟩
            · exact good run later
    · simp only [materialize,ite_eq_right test,reduceCtorEq] at resolved

theorem checked_plan_bound {lookup : ℕ → Option ℕ} {verify : ℕ → ℕ → ℕ → Bool}
    {stop start s out outside : ℕ} {plan : List (ℕ × ℕ)} {runs : List Run} {actual : ℕ → ℤ}
    (resolved : materialize lookup verify stop start plan=some runs)
    (accepted : ∀ {first cut recipe word}, lookup recipe=some word → verify first cut recipe=true →
      ∀ t, first ≤ t → t<cut → actual t ≤ view word t)
    (first : start ≤ s) (last : s<stop) (result : assemble outside runs=out) : actual s ≤ view out s := by
  obtain ⟨geometry,branches⟩ := materialized_properties resolved
  refine assembled_bound geometry first last ?_ result
  intro run used t low high
  obtain ⟨recipe,hasWord,passes⟩ := branches run used
  exact accepted hasWord passes t low high

#print axioms packed_truncation_bound
#print axioms packed_fallback_bound
#print axioms packed_neighbor_bound
#print axioms packed_correctedZero_bound
#print axioms packed_noLayer_bound
#print axioms assembled_bound
#print axioms checked_plan_bound

end OppermannP2.HalfTerminalQuadratic.RebatedPackedRuns
