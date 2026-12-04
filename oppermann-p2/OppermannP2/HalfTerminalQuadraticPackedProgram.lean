import LegendreP2.JointTerminalExpressions
import OppermannP2.HalfTerminalQuadraticPackedOffer

/-! Compile the quadratic terms on the even-address lattice. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedProgram

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (Expr bias scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)

set_option Elab.async false

def slot (m : ℕ) (up : Bool) : ℕ := 4+2*m+(if up then 0 else 1)

structure Reads (env : ℕ → ℕ → ℕ) (count : ℕ) (old : TerminalWords) : Prop where
  hard : ∀ i < count, (env 2 i:ℤ)=old.hard.pos (2*i) ∧ -(env 3 i:ℤ)=old.hard.neg (2*i)
  mark : ∀ m < 4, ∀ i < count, ∀ up, (env (slot m up) i:ℤ)-bias=old.marks m (2*i) up

def residual (m shift : ℕ) : Expr :=
  .sub (.num (33065+944*(m:ℤ)-2*(shift:ℤ))) (.add .coord .coord)

theorem residual_at (env : ℕ → ℕ → ℕ) (count i m shift : ℕ) :
    unitValue env count i (residual m shift)=channelResidual (2*(i+shift)) m := by
  simp only [residual,unitValue,channelResidual]
  push_cast
  ring

def translation (m shift : ℕ) (target : Expr) (up : Bool) : Expr :=
  let base := residual m shift
  let drift := if up then .sub target base else .sub base target
  .add (.get (slot m up) shift) (.hard drift 2 3 shift)

theorem translation_at {env : ℕ → ℕ → ℕ} {count i shift m target : ℕ} {old : TerminalWords}
    (reads : Reads env count old) (fit : i+shift < count) (channel : m < 4) {e : Expr}
    (atTarget : unitValue env count i e=target) (up : Bool) :
    unitValue env count i (translation m shift e up)=old.translation (2*(i+shift)) m target up := by
  cases up <;> simp [translation,unitValue,fit,reads.mark m channel _ fit,atTarget,residual_at,
    (reads.hard _ fit).1,(reads.hard _ fit).2,TerminalWords.translation,neg_sub]

def cut (initial : Bool) (level shift m : ℕ) : ℕ :=
  if initial then 0 else ((m+1)*level+1)/2-shift

private theorem cut_iff {initial : Bool} {i level shift m : ℕ} :
    ¬i < cut initial level shift m ↔ initial=true ∨ (m+1)*level ≤ 2*(i+shift) := by
  cases initial
  · simp only [cut,Bool.false_eq_true,ite_false,false_or]
    omega
  · simp [cut]

def translated (initial : Bool) (level shift : ℕ) (target : Expr) (up : Bool) : Expr :=
  let seed := if up then translation 0 shift target true else .num 0
  (List.range 4).foldl (fun offer m =>
    .left (cut initial level shift m) offer (.least offer (translation m shift target up))) seed

theorem translated_at {env : ℕ → ℕ → ℕ} {count i shift level target : ℕ} {old : TerminalWords}
    (reads : Reads env count old) (fit : i+shift < count) {e : Expr}
    (atTarget : unitValue env count i e=target) (initial up : Bool) :
    unitValue env count i (translated initial level shift e up)=
      old.translated initial level (2*(i+shift)) target up := by
  let chooseOffer (offer : Expr) (m : ℕ) :=
    Expr.left (cut initial level shift m) offer (.least offer (translation m shift e up))
  let read (price : ℤ) (m : ℕ) := if initial=true ∨ (m+1)*level ≤ 2*(i+shift) then
    min price (old.translation (2*(i+shift)) m target up) else price
  have advance (offer : Expr) (m : ℕ) (channel : m < 4) :
      unitValue env count i (chooseOffer offer m)=read (unitValue env count i offer) m := by
    unfold chooseOffer read
    simp only [unitValue]
    by_cases early : i < cut initial level shift m
    · rw [ite_eq_left early,ite_eq_right (fun h => (cut_iff.mpr h) early)]
    · rw [ite_eq_right early,ite_eq_left (cut_iff.mp early),translation_at reads fit channel atTarget]
  have fold (indices : List ℕ) (inRange : ∀ m∈indices,m < 4) (seed : Expr) :
      unitValue env count i (indices.foldl chooseOffer seed)=indices.foldl read (unitValue env count i seed) := by
    induction indices generalizing seed with
    | nil => rfl
    | cons m rest later =>
      simp only [List.foldl_cons]
      rw [later (fun j hj => inRange j (List.mem_cons_of_mem _ hj)),advance seed m (inRange m (by simp))]
  unfold translated TerminalWords.translated
  change unitValue env count i ((List.range 4).foldl chooseOffer _)=(List.range 4).foldl read _
  rw [fold (List.range 4) (fun _ => List.mem_range.mp)]
  cases up <;> simp only [ite_true,ite_false,Bool.false_eq_true,unitValue,
    translation_at reads fit (by decide : 0 < 4) atTarget]

def firstTarget (R m weight : ℕ) : Expr :=
  if R=2 then
    let origin := 33065+944*m
    .left ((origin+2-3*weight)/2) (residual m 0)
      (.sub (.num (((origin-weight)*3/2:ℕ):ℤ)) (.add .coord (.add .coord .coord)))
  else residual m 0

theorem firstTarget_at {env : ℕ → ℕ → ℕ} {count i m R : ℕ} {g : Group}
    (root : R=2 ∨ R=3) (rebate : 944 ≤ g.score) (fit : 2*i+2*g.score ≤ terminalHigh) :
    unitValue env count i (firstTarget R m (g.score-944))=
      firstResidual R (channelResidual (2*i) m).toNat (g.score-944) := by
  let a := (channelResidual (2*i) m).toNat
  let b := g.score-944
  let origin := 33065+944*m
  have double : 2*b < a := twice_weight_lt_residual rebate fit
  have positive : 0 < channelResidual (2*i) m := by
    change 2*b < (channelResidual (2*i) m).toNat at double
    omega
  have anchor : channelResidual (2*i) m=(a:ℤ) := (Int.toNat_of_nonneg positive.le).symm
  have offset : a=origin-2*i := by unfold a origin channelResidual; omega
  have originFit : 2*i+b ≤ origin := by unfold origin channelResidual at *; omega
  rcases root with rfl | rfl
  · have piece := quadratic_first_two_even rebate fit (m:=m)
    change firstResidual 2 a b=(if 3*b ≤ a then a else (origin-b)*3/2-3*i) at piece
    change unitValue env count i (firstTarget 2 m b)=firstResidual 2 a b
    have cuts : i < (origin+2-3*b)/2 ↔ 3*b ≤ a := by omega
    simp only [firstTarget,ite_true,unitValue,←cuts] at piece ⊢
    rw [piece]
    split_ifs
    · simpa only [Nat.add_zero,anchor] using residual_at env count i m 0
    · rw [Nat.cast_sub (show 3*i ≤ (origin-b)*3/2 by omega),Nat.cast_mul]
      push_cast
      ring
  · have piece := (quadratic_residuals_three (M:=2) double.le (by omega) (by decide)).1
    change unitValue env count i (firstTarget 3 m b)=firstResidual 3 a b
    rw [piece]
    simpa only [firstTarget,show (3:ℕ)≠2 by decide,ite_false,Nat.add_zero,anchor] using
      residual_at env count i m 0

def directed (factor den low high : ℕ) (read : Expr) : Expr :=
  .add (.term (factor*low/den) ((factor*high) ⌈/⌉ den) read) (.num 1)

theorem directed_at (env : ℕ → ℕ → ℕ) (count i factor den low high : ℕ) (read : Expr) :
    unitValue env count i (directed factor den low high read)=
      directedTerm Grid.Q factor den low high (unitValue env count i read) := by
  rfl

def quadratic (g : Group) (initial : Bool) (R level m : ℕ) : Expr :=
  let one := translated initial level (g.score/2) (firstTarget R m (g.score-944)) false
  let two := translated initial level (2*(g.score/2)) (residual m 0) true
  .add (.add (.get (slot m true) 0) (directed 2 (R+1) (g.low 1) (g.high 1) one))
    (directed 2 (R*(R+1)) (g.low 2) (g.high 2) two)

theorem quadratic_at {env : ℕ → ℕ → ℕ} {count i m R : ℕ} {g : Group} {old : TerminalWords}
    (reads : Reads env count old) (channel : m < 4) (parity : 2 ∣ g.score)
    (root : R=2 ∨ R=3) (rebate : 944 ≤ g.score) (fit : 2*i+2*g.score ≤ terminalHigh)
    (room : i+2*(g.score/2) < count) (initial : Bool) (level : ℕ) :
    unitValue env count i (quadratic g initial R level m)=
      old.packedQuadratic initial Grid.Q R level (2*i) m
        (channelResidual (2*i) m).toNat (g.score-944) g := by
  have live : i < count := by omega
  have firstLive : i+g.score/2 < count := by omega
  have firstAddress : 2*(i+g.score/2)=2*i+g.score := by omega
  have secondAddress : 2*(i+2*(g.score/2))=2*i+2*g.score := by omega
  have anchor : unitValue env count i (residual m 0)=((channelResidual (2*i) m).toNat:ℤ) := by
    have pos := twice_weight_lt_residual (m:=m) rebate fit
    rw [residual_at,Nat.add_zero,Int.toNat_of_nonneg (by omega)]
  have first := firstTarget_at (env:=env) (count:=count) (m:=m) root rebate fit
  have one := translated_at (level:=level) reads firstLive first initial false
  have two := translated_at (level:=level) reads room anchor initial true
  simp only [quadratic,unitValue,Nat.add_zero,ite_eq_left live,reads.mark m channel i live true,
    directed_at,one,two,firstAddress,secondAddress,TerminalWords.packedQuadratic]

#print axioms translated_at
#print axioms firstTarget_at
#print axioms quadratic_at

end OppermannP2.HalfTerminalQuadratic.PackedProgram
