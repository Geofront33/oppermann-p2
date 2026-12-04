import OppermannP2.HalfTerminalQuadraticPackedUnitMarkHigher1601

/-! Packed candidate programs on the unit-spaced physical sieve axis. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitPrograms

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (Expr view scalarTerm)
open LegendreP2.Joint.Terminal.Machine (coords coords_get fastShared_get unitValue)
open PackedProgram (slot)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open PackedUnitTruncation.Stage1601 (count)
open private addterm_up from LegendreP2.SimdStage

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section

abbrev basePair := HardReplay.Through1600.output
abbrev masks := Simd.Cache.make count

structure Context where
  old : PackedStage
  saved : PackedStage
  group : Group
  level : ℕ
  previousWeight : ℕ
  occupancy : ℕ
  corrections : ℕ → ℕ

def Context.regs (source : Context) (i : ℕ) : ℕ :=
  if 40 ≤ i then source.corrections (i-40)
  else if 24 ≤ i then source.saved.word ((i-24)/2) ((i-24)%2==0)
  else PackedStage.registers coords basePair source.old source.saved.hard 0 0 0 0 0 i

def Context.evaluate (source : Context) (expression : Expr) : Option ℕ :=
  PackedCache.evaluateShared count masks source.regs expression

theorem Context.eval_view {source : Context} {expression : Expr} {out s : ℕ}
    (live : s < count) (checked : source.evaluate expression=some out) :
    view out s=unitValue (fun c i=>digit (source.regs c) i) count s expression := by
  unfold Context.evaluate at checked
  rw [PackedCache.evaluateShared_eq] at checked
  exact fastShared_get source.regs _ (by decide) live (coords_get live) checked

def residual (m shift : ℕ) : Expr :=
  .sub (.num (33065+944*(m:ℤ)-(shift:ℤ))) .coord

theorem residual_at (env : ℕ→ℕ→ℕ) (s m shift : ℕ) :
    unitValue env count s (residual m shift)=channelResidual (s+shift) m := by
  simp only [residual,unitValue,channelResidual,Nat.cast_add]
  ring

private theorem old_mark {source : Context} {m s : ℕ} (small : m < 4) (up : Bool) :
    view (source.regs (slot m up)) s=(unitRead source.old).marks m s up := by
  interval_cases m <;> cases up <;> rfl

private theorem old_hard (source : Context) (s : ℕ) :
    (digit (source.regs 2) s:ℤ)=(unitRead source.old).hard.pos s ∧
    -(digit (source.regs 3) s:ℤ)=(unitRead source.old).hard.neg s := ⟨rfl,rfl⟩

private theorem saved_hard (source : Context) (s : ℕ) :
    (digit (source.regs 12) s:ℤ)=(unitRead source.saved).hard.pos s ∧
    -(digit (source.regs 13) s:ℤ)=(unitRead source.saved).hard.neg s := ⟨rfl,rfl⟩

private theorem saved_mark {source : Context} {m s : ℕ} (small : m < 4) (up : Bool) :
    view (source.regs (24+2*m+(if up then 0 else 1))) s=(unitRead source.saved).marks m s up := by
  interval_cases m <;> cases up <;> rfl

private def child (previousWeight m shift : ℕ) (up : Bool) : Expr :=
  if m < 4 then .get (slot m up) shift
  else
    let drift := 944*((m:ℤ)-3)
    let moved := Expr.add (.get (slot 3 up) shift) (.hard (.num (if up then drift else -drift)) 2 3 shift)
    if up then
      .least moved (.add (.hard (.num previousWeight) 0 1 shift)
        (.hard (.sub (residual m shift) (.num previousWeight)) 2 3 shift))
    else moved

private theorem child_at {source : Context} {s m shift : ℕ} (room : s+shift < count) (up : Bool) :
    unitValue (fun c i=>digit (source.regs c) i) count s (child source.previousWeight m shift up)=
      (unitRead source.old).compactChild HardReplay.base false source.previousWeight (s+shift) m up := by
  by_cases small : m < 4
  · simpa only [child,ite_eq_left small,unitValue,ite_eq_left room,view,
      TerminalWords.compactChild] using old_mark (source:=source) (s:=s+shift) small up
  have drift : channelResidual (s+shift) m-channelResidual (s+shift) 3 = 944*((m:ℤ)-3) := by
    unfold channelResidual
    ring
  have baseP : (digit (source.regs 0) (s+shift):ℤ)=HardReplay.base.pos (s+shift) := rfl
  have baseN : -(digit (source.regs 1) (s+shift):ℤ)=HardReplay.base.neg (s+shift) := rfl
  have h := old_hard source (s+shift)
  have stored := old_mark (source:=source) (s:=s+shift) (m:=3) (by decide) up
  cases up <;> simp only [child,ite_eq_right small,TerminalWords.compactChild,unitValue,
    Bool.false_eq_true,false_and,ite_false,ite_true,true_and,drift,ite_eq_left room,residual_at,
    h.1,h.2,baseP,baseN,view] at stored ⊢ <;> rw [stored]
  have full : linear source.previousWeight (HardReplay.base.pos (s+shift))
      (HardReplay.base.neg (s+shift))=source.previousWeight*HardReplay.base.pos (s+shift) :=
    ite_eq_left (Int.natCast_nonneg _)
  rw [full]

private def layer (g : Group) (previousWeight m k : ℕ) (up : Bool) : Expr :=
  let read := child previousWeight (m+k) (k*g.score) (flip up k)
  if k=0 then read else .term (g.low k) (g.high k) read

def accumulated (g : Group) (previousWeight m : ℕ) (up : Bool) : ℕ→Expr
  | 0 => layer g previousWeight m 0 up
  | k+1 => .add (accumulated g previousWeight m up k) (layer g previousWeight m (k+1) up)

private theorem layer_at {source : Context} {s m k : ℕ} (fit : s+k*source.group.score < count) (up : Bool) :
    unitValue (fun c i=>digit (source.regs c) i) count s
      (layer source.group source.previousWeight m k up)=
    term Grid.Q source.group (fun j => (unitRead source.old).compactChild HardReplay.base false
      source.previousWeight (s+j*source.group.score) (m+j) (flip up j)) k := by
  by_cases zero : k=0
  · subst k
    simpa only [layer,term,ite_true] using child_at (source:=source) (m:=m+0) fit (flip up 0)
  · simp only [layer,term,ite_eq_right zero,unitValue,child_at fit,scalarTerm,addterm]

private theorem accumulated_at {source : Context} {s m k : ℕ} (fit : s+k*source.group.score < count)
    (up : Bool) :
    unitValue (fun c i=>digit (source.regs c) i) count s
      (accumulated source.group source.previousWeight m up k)=
    ∑ j ∈ range (k+1),term Grid.Q source.group (fun j => (unitRead source.old).compactChild HardReplay.base false
      source.previousWeight (s+j*source.group.score) (m+j) (flip up j)) j := by
  induction k with
  | zero => simpa only [accumulated,Nat.zero_add,sum_range_one] using layer_at (m:=m) fit up
  | succ k ih =>
    have earlier : s+k*source.group.score < count := by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt fit
    simp only [accumulated,unitValue,ih earlier,sum_range_succ,layer_at fit]

def correction (g : Group) (m j : ℕ) : Expr :=
  if j < g.size then
    .hard (.sub (.num (((j+1:ℕ):ℤ)*(g.score-944:ℕ))) (residual m 0)) (40+j) 19 ((j+1)*g.score)
  else .num 0

def truncation (g : Group) (previousWeight m j : ℕ) (up : Bool) : Expr :=
  .add (accumulated g previousWeight m up j) (correction g m j)

def CorrectionChecked (source : Context) (j : ℕ) : Prop :=
  masks.mulDiv source.old.hard.a (source.group.high (j+1)) true=some (source.corrections j)

private theorem correction_read {source : Context} {j s : ℕ}
    (checked : CorrectionChecked source j) (live : s < count) :
    (digit (source.regs (40+j)) s:ℤ)=addterm Grid.Q source.group ((unitRead source.old).hard.pos s) (j+1) := by
  have ok : Simd.words.mulDiv count source.old.hard.a (source.group.high (j+1)) true=some
      (source.corrections j) := by
    rw [←Simd.leanWords_eq]
    simpa only [CorrectionChecked,masks,Simd.Cache.mulDiv_eq,Simd.leanWords] using checked
  have value := Simd.words_correct.mulDiv_get ok live
  have lane : source.regs (40+j)=source.corrections j := by simp [Context.regs]
  change digit (source.corrections j) s=(digit source.old.hard.a s*source.group.high (j+1)+(Grid.Q-1))/Grid.Q at value
  rw [lane]
  change (digit (source.corrections j) s:ℤ)=addterm Grid.Q source.group (digit source.old.hard.a s) (j+1)
  rw [addterm_up,value]

theorem truncation_at {source : Context} {s m j : ℕ} {up : Bool}
    (inside : s+j*source.group.score < count)
    (extra : j < source.group.size →
      channelResidual s m < ((j+1:ℕ):ℤ)*(source.group.score-944:ℕ) →
      s+(j+1)*source.group.score < count)
    (checked : CorrectionChecked source j) :
    unitValue (fun c i=>digit (source.regs c) i) count s
      (truncation source.group source.previousWeight m j up)=
    (unitRead source.old).compactTruncated HardReplay.base false up Grid.Q source.previousWeight s m j source.group := by
  simp only [truncation,unitValue,TerminalWords.compactTruncated,accumulated_at inside]
  congr 1
  unfold correction TerminalWords.correction
  by_cases more : j < source.group.size
  · simp only [ite_eq_left more,unitValue,residual_at,Nat.add_zero]
    have zero : -(digit (source.regs 19) (s+(j+1)*source.group.score):ℤ)=0 := by
      change -(digit 0 _:ℤ)=0
      simp [SimdWords.digit]
    let gap := ((j+1:ℕ):ℤ)*(source.group.score-944:ℕ)-channelResidual s m
    change linear gap _ _=max 0 gap*_
    by_cases charge : 0 < gap
    · rw [linear,ite_eq_left charge.le,max_eq_right charge.le,correction_read checked (extra more (by omega))]
    · have small : gap ≤ 0 := by omega
      rw [max_eq_left small,zero_mul,zero]
      unfold linear
      split
      · have noGap : gap=0 := by omega
        rw [noGap,zero_mul]
      · exact mul_zero _
  · simp only [ite_eq_right more,unitValue]

def fallback (g : Group) (m : ℕ) (up : Bool) : Expr :=
  let a := residual m 0
  if up then .add (.hard (.num (g.score-944:ℕ)) 0 1 0)
    (.hard (.sub a (.num (g.score-944:ℕ))) 12 13 0)
  else .hard (.sub (.num 0) a) 12 13 0

theorem fallback_at (source : Context) (s m : ℕ) (up : Bool) :
    unitValue (fun c i=>digit (source.regs c) i) count s (fallback source.group m up)=
      fallbackAt HardReplay.base (unitRead source.saved).hard s m (source.group.score-944) up := by
  have baseP : (digit (source.regs 0) s:ℤ)=HardReplay.base.pos s := rfl
  have baseN : -(digit (source.regs 1) s:ℤ)=HardReplay.base.neg s := rfl
  have h := saved_hard source s
  cases up <;> simp only [fallback,unitValue,residual_at,fallbackAt,Nat.add_zero,zero_sub,
    h.1,h.2,baseP,baseN,ite_true,ite_false,Bool.false_eq_true]
  rw [linear,ite_eq_left (Int.natCast_nonneg _)]

def neighbor (m : ℕ) (up : Bool) : Expr :=
  .add (.get (24+2*m+(if up then 0 else 1)) 0) (.hard (.num (if up then 944 else -944)) 12 13 0)

theorem neighbor_at {source : Context} {s m : ℕ} (live : s < count) (small : m < 4) (up : Bool) :
    unitValue (fun c i=>digit (source.regs c) i) count s (neighbor m up)=
      neighborAt (unitRead source.saved).hard s ((unitRead source.saved).marks m s up) up := by
  have h := saved_hard source s
  have stored := saved_mark (source:=source) (s:=s) small up
  unfold view at stored
  simp only [neighbor,unitValue,Nat.add_zero,ite_eq_left live,neighborAt,h.1,h.2,stored]

#print axioms truncation_at
#print axioms fallback_at
#print axioms neighbor_at

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitPrograms
