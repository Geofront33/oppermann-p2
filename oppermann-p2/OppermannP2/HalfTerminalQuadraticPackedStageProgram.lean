import OppermannP2.HalfTerminalQuadraticPackedProgram
import OppermannP2.HalfTerminalQuadraticPackedStage

/-! Compile the ordinary marked offers to the same even-address machine as the quadratic offers. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedProgram

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (Expr scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)

set_option Elab.async false
set_option maxRecDepth 10000

structure StageReads (env : ℕ → ℕ → ℕ) (count : ℕ) (g : Group)
    (old : TerminalWords) (base updated : Table) : Prop extends Reads env count old where
  baseRead : ∀ i < count, (env 0 i:ℤ)=base.pos (2*i)
  updatedRead : ∀ i < count, (env 12 i:ℤ)=updated.pos (2*i) ∧ -(env 13 i:ℤ)=updated.neg (2*i)
  correctionRead : ∀ j < 5, ∀ i < count, (env (14+j) i:ℤ)=addterm Grid.Q g (old.hard.pos (2*i)) (j+1)
  zeroRead : ∀ i, env 19 i=0

def signedExpr (up : Bool) (e : Expr) : Expr := if up then e else .sub (.num 0) e

def fallback (m weight : ℕ) (up : Bool) : Expr :=
  if up then .add (.hard (.num weight) 0 1 0) (.hard (.sub (residual m 0) (.num weight)) 12 13 0)
  else .hard (signedExpr false (residual m 0)) 12 13 0

theorem fallback_at {env : ℕ → ℕ → ℕ} {count i m weight : ℕ} {g : Group} {old : TerminalWords}
    {base updated : Table} (reads : StageReads env count g old base updated) (fit : i < count) (up : Bool) :
    unitValue env count i (fallback m weight up)=fallbackAt base updated (2*i) m weight up := by
  cases up <;> simp [fallback,signedExpr,unitValue,residual_at,fallbackAt,linear,
    reads.baseRead i fit,(reads.updatedRead i fit).1,(reads.updatedRead i fit).2]

def child (initial up : Bool) (previousWeight shift m : ℕ) : Expr :=
  if m < 4 then .get (slot m up) shift else
    let moved := .add (.get (slot 3 up) shift)
      (.hard (.num (if up then 944*((m:ℤ)-3) else -(944*((m:ℤ)-3)))) 2 3 shift)
    if up=true ∧ initial=false then
      .least moved (.add (.hard (.num previousWeight) 0 1 shift)
        (.hard (.sub (residual m shift) (.num previousWeight)) 2 3 shift))
    else moved

theorem child_at {env : ℕ → ℕ → ℕ} {count i shift m previousWeight : ℕ} {g : Group} {old : TerminalWords}
    {base updated : Table} (reads : StageReads env count g old base updated) (fit : i+shift < count)
    (initial up : Bool) :
    unitValue env count i (child initial up previousWeight shift m)=
      old.compactChild base initial previousWeight (2*(i+shift)) m up := by
  by_cases small : m < 4
  · simp [child,TerminalWords.compactChild,small,unitValue,fit,reads.mark m small _ fit]
  have drift : channelResidual (2*(i+shift)) m-channelResidual (2*(i+shift)) 3=944*((m:ℤ)-3) := by
    unfold channelResidual
    ring
  cases up <;> cases initial <;>
    simp [child,TerminalWords.compactChild,small,unitValue,fit,reads.mark 3 (by decide) _ fit,
      reads.baseRead _ fit,(reads.hard _ fit).1,(reads.hard _ fit).2,residual_at,drift,linear]

def layer (g : Group) (initial up : Bool) (previousWeight m j : ℕ) : Expr :=
  let old := child initial (flip up j) previousWeight (j*(g.score/2)) (m+j)
  if j=0 then old else .term (g.low j) (g.high j) old

private theorem layer_at {env : ℕ → ℕ → ℕ} {count i m j previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (parity : 2 ∣ g.score) (fits : i+j*(g.score/2) < count) (initial up : Bool) :
    unitValue env count i (layer g initial up previousWeight m j)=
      term Grid.Q g (fun k => old.compactChild base initial previousWeight (2*i+k*g.score) (m+k) (flip up k)) j := by
  have shift : 2*(i+j*(g.score/2))=2*i+j*g.score := by
    have even : 2*(g.score/2)=g.score := by omega
    rw [Nat.mul_add,Nat.mul_left_comm 2,even]
  have value := child_at (m:=m+j) (previousWeight:=previousWeight) reads fits initial (flip up j)
  rw [shift] at value
  unfold layer term
  split
  next eq => rw [value,eq]
  next => simp only [unitValue,value,scalarTerm,addterm]

def accumulated (g : Group) (initial up : Bool) (previousWeight m : ℕ) : ℕ → Expr
  | 0 => layer g initial up previousWeight m 0
  | j+1 => .add (accumulated g initial up previousWeight m j) (layer g initial up previousWeight m (j+1))

private theorem accumulated_at {env : ℕ → ℕ → ℕ} {count i m j previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (parity : 2 ∣ g.score) (fits : i+j*(g.score/2) < count) (initial up : Bool) :
    unitValue env count i (accumulated g initial up previousWeight m j)=
      ∑ k ∈ range (j+1), term Grid.Q g (fun t =>
        old.compactChild base initial previousWeight (2*i+t*g.score) (m+t) (flip up t)) k := by
  induction j with
  | zero => simp only [accumulated,Nat.zero_add,Finset.sum_range_one,layer_at reads parity fits initial up]
  | succ j ih =>
    have before : i+j*(g.score/2) < count := (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt fits
    simp only [accumulated,unitValue,Finset.sum_range_succ,ih before,layer_at reads parity fits initial up]

def correctionExpr (g : Group) (m j : ℕ) : Expr :=
  if j < g.size ∧ j < 5 then
    .hard (.sub (.num (((j+1:ℕ):ℤ)*(g.score-944:ℕ))) (residual m 0)) (14+j) 19 ((j+1)*(g.score/2))
  else .num 0

private theorem correction_at {env : ℕ → ℕ → ℕ} {count i m j : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (parity : 2 ∣ g.score) (fits : ∀ (_ : j < g.size),
      channelResidual (2*i) m < ((j+1:ℕ):ℤ)*(g.score-944:ℕ) → j < 5 ∧ i+(j+1)*(g.score/2) < count) :
    unitValue env count i (correctionExpr g m j)=old.correction Grid.Q (2*i) m j g := by
  by_cases extra : j < g.size
  · let gap := ((j+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual (2*i) m
    by_cases positive : 0 < gap
    · obtain ⟨small,room⟩ := fits extra (by unfold gap at positive; omega)
      have shift : 2*(i+(j+1)*(g.score/2))=2*i+(j+1)*g.score := by
        have even : 2*(g.score/2)=g.score := by omega
        rw [Nat.mul_add,Nat.mul_left_comm 2,even]
      simp only [correctionExpr,TerminalWords.correction,extra,small,true_and,ite_true,unitValue,residual_at,
        Nat.add_zero,reads.correctionRead j small _ room,shift,linear,gap,ite_eq_left positive.le,max_eq_right positive.le]
    · have smallGap : gap ≤ 0 := le_of_not_gt positive
      rw [TerminalWords.correction,ite_eq_left extra]
      change unitValue env count i (correctionExpr g m j)=max 0 gap*_
      rw [max_eq_left smallGap,zero_mul]
      unfold correctionExpr
      split
      next =>
        simp only [unitValue,residual_at,Nat.add_zero,reads.zeroRead,linear]
        change (if 0 ≤ gap then gap * _ else _) = 0
        by_cases zero : gap=0
        · simp [zero]
        · rw [ite_eq_right (by omega : ¬0 ≤ gap)]
          exact mul_zero _
      next => rfl
  · simp [correctionExpr,TerminalWords.correction,extra,unitValue]

private theorem depth_iff {g : Group} {count i j : ℕ} (top : 2*count=terminalHigh+1)
    (live : i < count) (parity : 2 ∣ g.score) (positive : 0 < g.score) :
    j ≤ stageDegree g (2*i) ↔ j≤5 ∧ j≤g.size ∧ i+j*(g.score/2) < count := by
  have shift : 2*(i+j*(g.score/2))=2*i+j*g.score := by
    have even : 2*(g.score/2)=g.score := by omega
    rw [Nat.mul_add,Nat.mul_left_comm 2,even]
  simp only [stageDegree,le_min_iff,Nat.le_div_iff_mul_le positive]
  constructor
  · intro ⟨small,size,room⟩
    exact ⟨small,size,by omega⟩
  · intro ⟨small,size,room⟩
    exact ⟨small,size,by omega⟩

def truncationCut (count : ℕ) (g : Group) (m j : ℕ) : ℕ :=
  let first := count-j*(g.score/2)
  let noCorrection := if j < g.size then (33065+944*m+2-(j+1)*(g.score-944))/2 else count
  let extra := if j < g.size ∧ j < 5 then count-(j+1)*(g.score/2) else 0
  min first (max noCorrection extra)

private theorem truncationCut_iff {g : Group} {count i m j : ℕ} {up : Bool}
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (positive : 0 < g.score)
    (small : j≤5) (size : j≤g.size) (legality : legal up j g.size) :
    i < truncationCut count g m j ↔ truncationAvailable g (2*i) m j up := by
  have ordinary : i < count-j*(g.score/2) ↔ j ≤ stageDegree g (2*i) := by
    rw [depth_iff top live parity positive]
    omega
  let extra := if j < g.size ∧ j < 5 then count-(j+1)*(g.score/2) else 0
  let need := ((j+1:ℕ):ℤ)*(g.score-944:ℕ)
  have debt : (i < (if j < g.size then (33065+944*m+2-(j+1)*(g.score-944))/2 else count) ∨ i < extra) ↔
      (j < g.size → channelResidual (2*i) m < need → j+1 ≤ stageDegree g (2*i)) := by
    by_cases more : j < g.size
    · have next : i < extra ↔ j+1 ≤ stageDegree g (2*i) := by
        rw [depth_iff top live parity positive]
        unfold extra
        by_cases fits : j < 5
        · rw [ite_eq_left ⟨more,fits⟩]
          omega
        · rw [ite_eq_right (fun h => fits h.2)]
          omega
      have free : i < (33065+944*m+2-(j+1)*(g.score-944))/2 ↔ ¬channelResidual (2*i) m < need := by
        unfold need channelResidual
        rw [←Nat.cast_mul]
        omega
      simp only [more,true_implies,next]
      tauto
    · simp [more,live]
  unfold truncationCut truncationAvailable
  rw [lt_min_iff,lt_max_iff,ordinary,debt]
  simp only [legality,true_and,need]

def ordinary (count : ℕ) (g : Group) (initial up : Bool) (previousWeight m : ℕ) (offer : Expr) (j : ℕ) : Expr :=
  if j≤5 ∧ j≤g.size ∧ legal up j g.size then
    let candidate := .add (accumulated g initial up previousWeight m j) (correctionExpr g m j)
    .left (truncationCut count g m j) (.least offer candidate) offer
  else offer

private theorem ordinary_at {env : ℕ → ℕ → ℕ} {count i m previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (positive : 0 < g.score)
    (initial up : Bool) (offer : Expr) (j : ℕ) :
    unitValue env count i (ordinary count g initial up previousWeight m offer j)=
      if truncationAvailable g (2*i) m j up then
        min (unitValue env count i offer) (old.compactTruncated base initial up Grid.Q previousWeight (2*i) m j g)
      else unitValue env count i offer := by
  unfold ordinary
  by_cases room : j≤5 ∧ j≤g.size ∧ legal up j g.size
  · simp only [ite_eq_left room,unitValue]
    have cutoff := truncationCut_iff top live parity positive room.1 room.2.1 room.2.2 (m:=m)
    by_cases allowed : truncationAvailable g (2*i) m j up
    · rw [ite_eq_left (cutoff.2 allowed),ite_eq_left allowed]
      have fit := (depth_iff top live parity positive).1 allowed.1 |>.2.2
      have extra (larger : j < g.size) (need : channelResidual (2*i) m < ((j+1:ℕ):ℤ)*(g.score-944:ℕ)) :
          j < 5 ∧ i+(j+1)*(g.score/2) < count := by
        have allowedNext := (depth_iff top live parity positive).1 (allowed.2.2 larger need)
        exact ⟨by omega,allowedNext.2.2⟩
      rw [accumulated_at reads parity fit initial up,correction_at reads parity extra,TerminalWords.compactTruncated]
    · rw [ite_eq_right (fun early => allowed (cutoff.1 early)),ite_eq_right allowed]
  · have unavailable : ¬truncationAvailable g (2*i) m j up := fun active =>
      let fit := (depth_iff top live parity positive).1 active.1
      room ⟨fit.1,fit.2.1,active.2.1⟩
    rw [ite_eq_right room,ite_eq_right unavailable]

private theorem ordinaryFold_at {env : ℕ → ℕ → ℕ} {count i m previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (positive : 0 < g.score)
    (initial up : Bool) (choices : List ℕ) (seed : Expr) :
    unitValue env count i (choices.foldl (ordinary count g initial up previousWeight m) seed)=
      (choices.filterMap (fun j => if truncationAvailable g (2*i) m j up then
        some (old.compactTruncated base initial up Grid.Q previousWeight (2*i) m j g) else none)).foldl min
        (unitValue env count i seed) := by
  induction choices generalizing seed with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons,ih,ordinary_at reads top live parity positive initial up seed j]
    by_cases active : truncationAvailable g (2*i) m j up
    · simp only [List.filterMap_cons,ite_eq_left active,List.foldl_cons]
    · simp only [List.filterMap_cons,ite_eq_right active]

def withQuadratic (count : ℕ) (g : Group) (initial up : Bool) (level m : ℕ) (offer : Expr) : Expr :=
  if up=true ∧ 2≤g.size then
    .left (count-2*(g.score/2))
      (.least (.least offer (quadratic g initial 2 level m)) (quadratic g initial 3 level m)) offer
  else offer

private theorem withQuadratic_at {env : ℕ → ℕ → ℕ} {count i m level : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (rebate : 944≤g.score)
    (channel : m < 4) (initial up : Bool) (offer : Expr) :
    unitValue env count i (withQuadratic count g initial up level m offer)=
      (if up=true ∧ 2 ≤ stageDegree g (2*i) then
        [old.packedQuadratic initial Grid.Q 2 level (2*i) m (channelResidual (2*i) m).toNat (g.score-944) g,
         old.packedQuadratic initial Grid.Q 3 level (2*i) m (channelResidual (2*i) m).toNat (g.score-944) g]
      else []).foldl min (unitValue env count i offer) := by
  let active := up=true ∧ 2 ≤ stageDegree g (2*i)
  have depths := depth_iff (j:=2) top live parity (by omega : 0 < g.score)
  by_cases room : up=true ∧ 2≤g.size
  · by_cases fits : i+2*(g.score/2) < count
    · have accept : active := ⟨room.1,depths.2 ⟨by decide,room.2,fits⟩⟩
      have physical : 2*i+2*g.score ≤ terminalHigh := by omega
      have first := quadratic_at reads.toReads channel parity (Or.inl rfl : 2=2 ∨ 2=3) rebate physical fits initial level
      have second := quadratic_at reads.toReads channel parity (Or.inr rfl : 3=2 ∨ 3=3) rebate physical fits initial level
      simp only [withQuadratic,ite_eq_left room,unitValue,ite_eq_left (by omega : i<count-2*(g.score/2)),
        ite_eq_left (show up=true ∧ 2 ≤ stageDegree g (2*i) from accept),first,second,List.foldl_cons,List.foldl_nil]
    · have denied : ¬active := fun found => fits (depths.1 found.2).2.2
      simp only [withQuadratic,ite_eq_left room,unitValue,ite_eq_right (by omega : ¬i<count-2*(g.score/2)),
        ite_eq_right (show ¬(up=true ∧ 2 ≤ stageDegree g (2*i)) from denied),List.foldl_nil]
  · have denied : ¬active := fun found => room ⟨found.1,(depths.1 found.2).2.1⟩
    simp only [withQuadratic,ite_eq_right room,
      ite_eq_right (show ¬(up=true ∧ 2 ≤ stageDegree g (2*i)) from denied),List.foldl_nil]

def offers (count : ℕ) (g : Group) (initial up : Bool) (level previousWeight m : ℕ) : Expr :=
  let seed := fallback m (g.score-944) up
  let scanned := (List.range 6).foldl (ordinary count g initial up previousWeight m) seed
  withQuadratic count g initial up level m scanned

theorem offers_at {env : ℕ → ℕ → ℕ} {count i m level previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (rebate : 944≤g.score)
    (channel : m < 4) (initial up : Bool) :
    unitValue env count i (offers count g initial up level previousWeight m)=
      old.compactOffers base updated initial up Grid.Q level previousWeight (2*i) m g := by
  rw [offers,withQuadratic_at reads top live parity rebate channel initial up,
    ordinaryFold_at reads top live parity (by omega : 0<g.score),fallback_at reads live up]
  simp only [TerminalWords.compactOffers,List.foldl_append]

def marked (count : ℕ) (g : Group) (initial up : Bool) (level previousWeight : ℕ) : ℕ → Expr
  | 0 => offers count g initial up level previousWeight 0
  | m+1 => .least (offers count g initial up level previousWeight (m+1))
    (.add (marked count g initial up level previousWeight m) (.hard (.num (if up then 944 else -944)) 12 13 0))

theorem marked_at {env : ℕ → ℕ → ℕ} {count i m level previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base updated : Table} (reads : StageReads env count g old base updated)
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (rebate : 944≤g.score)
    (channel : m < 4) (initial up : Bool) :
    unitValue env count i (marked count g initial up level previousWeight m)=
      nextMark (fun j s sign => old.compactOffers base updated initial sign Grid.Q level previousWeight s j g)
        updated m (2*i) up := by
  induction m with
  | zero => exact offers_at reads top live parity rebate channel initial up
  | succ m previous =>
    simp only [marked,unitValue,offers_at reads top live parity rebate channel initial up,nextMark.eq_2,
      previous (by omega : m<4),neighborAt,Nat.add_zero,(reads.updatedRead i live).1,(reads.updatedRead i live).2]

def markedColumn (count : ℕ) (g : Group) (initial up : Bool) (level previousWeight m : ℕ) : Expr :=
  .left ((m+1)*(g.score/2)) (.get (slot m up) 0) (marked count g initial up level previousWeight m)

theorem markedColumn_at {env : ℕ → ℕ → ℕ} {count i m level previousWeight : ℕ} {g : Group}
    {old : TerminalWords} {base : Table}
    (reads : StageReads env count g old base (step Grid.Q terminalHigh g old.hard))
    (top : 2*count=terminalHigh+1) (live : i < count) (parity : 2 ∣ g.score) (rebate : 944≤g.score)
    (channel : m < 4) (active : (m+1)*g.score≤2*i) (initial up : Bool) :
    unitValue env count i (markedColumn count g initial up level previousWeight m)=
      (old.compactAdvance base initial Grid.Q level previousWeight g).marks m (2*i) up := by
  have even : 2*(g.score/2)=g.score := by omega
  have width : 2*((m+1)*(g.score/2))=(m+1)*g.score := by rw [Nat.mul_left_comm 2,even]
  rw [markedColumn,unitValue,ite_eq_right (by omega : ¬i < (m+1)*(g.score/2))]
  exact marked_at reads top live parity rebate channel initial up

#print axioms fallback_at
#print axioms child_at
#print axioms markedColumn_at

end OppermannP2.HalfTerminalQuadratic.PackedProgram
