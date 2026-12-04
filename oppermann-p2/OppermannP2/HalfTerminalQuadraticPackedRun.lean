import LegendreP2.JointTerminalSharedExpr
import LegendreP2.SimdCachedOps
import OppermannP2.HalfTerminalQuadraticLattice
import OppermannP2.HalfTerminalQuadraticPackedHard
import OppermannP2.HalfTerminalQuadraticPackedStageProgram

/-! One reusable checked execution of a row-independent marked stage. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (fastShared fastShared_get)
open PackedProgram (slot markedColumn)

set_option Elab.async false
set_option maxRecDepth 16000
attribute [local irreducible] FiniteSieve.step

structure PackedStage where
  hard : Pair
  mark0 : Pair
  mark1 : Pair
  mark2 : Pair
  mark3 : Pair

def PackedStage.channel (p : PackedStage) : ℕ → Pair
  | 0 => p.mark0
  | 1 => p.mark1
  | 2 => p.mark2
  | _ => p.mark3

def PackedStage.word (p : PackedStage) (m : ℕ) (up : Bool) : ℕ :=
  let c := p.channel m
  if up then c.a else c.b

def PackedStage.read (p : PackedStage) : TerminalWords :=
  ⟨⟨fun s => digit p.hard.a (s/2),fun s => -(digit p.hard.b (s/2):ℤ)⟩,
    fun m s up => view (p.word m up) (s/2)⟩

def PackedStage.registers (coordinate : ℕ) (base : Pair) (old : PackedStage) (updated : Pair)
    (c1 c2 c3 c4 c5 : ℕ) : ℕ → ℕ
  | 0 => base.a
  | 1 => base.b
  | 2 => old.hard.a
  | 3 => old.hard.b
  | 4 => old.mark0.a
  | 5 => old.mark0.b
  | 6 => old.mark1.a
  | 7 => old.mark1.b
  | 8 => old.mark2.a
  | 9 => old.mark2.b
  | 10 => old.mark3.a
  | 11 => old.mark3.b
  | 12 => updated.a
  | 13 => updated.b
  | 14 => c1
  | 15 => c2
  | 16 => c3
  | 17 => c4
  | 18 => c5
  | 20 => coordinate
  | _ => 0

def PackedStage.evaluatePair (count : ℕ) (input : ℕ → ℕ) (g : Group)
    (initial : Bool) (level previousWeight m : ℕ) : Option Pair := do
  let upper ← fastShared count input (markedColumn count g initial true level previousWeight m)
  let lower ← fastShared count input (markedColumn count g initial false level previousWeight m)
  return ⟨upper,lower⟩

def PackedStage.stepWith (half : ℕ) (masks : Simd.Cache.Masks) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (evaluate : (ℕ → ℕ) → ℕ → Option Pair) : Option PackedStage := do
  let count := half+1
  let after ← evenHardStage (Simd.Cache.words count masks) half g old.hard
  let correction j := masks.mulDiv old.hard.a (g.high j) true
  let input := registers coordinate base old after
    (←correction 1) (←correction 2) (←correction 3) (←correction 4) (←correction 5)
  return ⟨after,←evaluate input 0,←evaluate input 1,←evaluate input 2,←evaluate input 3⟩

def PackedStage.step (half : ℕ) (masks : Simd.Cache.Masks) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (initial : Bool) (level previousWeight : ℕ) : Option PackedStage :=
  stepWith half masks coordinate base old g
    (fun input m => evaluatePair (half+1) input g initial level previousWeight m)

/-- Large proposals may check the hard part, corrections and marked pairs in separate kernel reductions. -/
theorem PackedStage.step_of_parts {half coordinate c1 c2 c3 c4 c5 : ℕ} {masks : Simd.Cache.Masks}
    {base : Pair} {old after : PackedStage} {g : Group} {initial : Bool} {level previousWeight : ℕ}
    (checkedHard : evenHardStage (Simd.Cache.words (half+1) masks) half g old.hard=some after.hard)
    (first : masks.mulDiv old.hard.a (g.high 1) true=some c1)
    (second : masks.mulDiv old.hard.a (g.high 2) true=some c2)
    (third : masks.mulDiv old.hard.a (g.high 3) true=some c3)
    (fourth : masks.mulDiv old.hard.a (g.high 4) true=some c4)
    (fifth : masks.mulDiv old.hard.a (g.high 5) true=some c5)
    (marks : ∀ m < 4,
      evaluatePair (half+1) (registers coordinate base old after.hard c1 c2 c3 c4 c5)
        g initial level previousWeight m=some (after.channel m)) :
    step half masks coordinate base old g initial level previousWeight=some after := by
  cases after
  simp only [step,stepWith,bind,pure,checkedHard,first,second,third,fourth,fifth,Option.bind_some,
    marks _ (by decide : 0 < 4),marks _ (by decide : 1 < 4),marks _ (by decide : 2 < 4),
    marks _ (by decide : 3 < 4),channel]

private theorem packed_positive_term (g : Group) (n j : ℕ) :
    addterm Grid.Q g (n:ℤ) j=(((n*g.high j+(Grid.Q-1))/Grid.Q:ℕ):ℤ) := by
  simp only [addterm,ite_eq_left (Int.natCast_nonneg n),ceilZ,Grid.Q,Int.natCast_ediv,Nat.cast_add]
  norm_num
  omega

private theorem hardRegisters {half i : ℕ} {words : Table} {packed : Pair}
    (agrees : Simd.Agrees Simd.words half (evenColumns words) packed) (live : i ≤ half) :
    (digit packed.a i:ℤ)=words.pos (2*i) ∧ -(digit packed.b i:ℤ)=words.neg (2*i) :=
  ⟨(agrees i live).1.symm,(agrees i live).2.symm⟩

structure PackedStage.Agrees (half level : ℕ) (expected : TerminalWords) (after : PackedStage) : Prop where
  hard : Simd.Agrees Simd.words half (evenColumns expected.hard) after.hard
  marked : ∀ m < 4, ∀ i ≤ half, (m+1)*level ≤ 2*i → ∀ up,
    view (after.word m up) i=expected.marks m (2*i) up

theorem PackedStage.step_agrees {half coordinate : ℕ} {base : Pair} {old after : PackedStage}
    {baseWords : Table} {oldWords : TerminalWords} {g : Group} {initial : Bool} {level previousWeight : ℕ}
    (top : terminalHigh=2*half+1) (count : half+1≤34176)
    (parity : 2 ∣ g.score) (rebate : 944≤g.score)
    (coords : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns baseWords) base)
    (hardRead : Simd.Agrees Simd.words half (evenColumns oldWords.hard) old.hard)
    (marksRead : ∀ m < 4, ∀ i ≤ half, ∀ up, view (old.word m up) i=oldWords.marks m (2*i) up)
    (computed : step half (Simd.Cache.make (half+1)) coordinate base old g initial level previousWeight=some after) :
    after.Agrees half g.score (oldWords.compactAdvance baseWords initial Grid.Q level previousWeight g) := by
  simp only [step,stepWith,Simd.Cache.words_eq,Simd.leanWords_eq,Simd.Cache.mulDiv_eq,mulDiv80_eq,
    bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at computed
  obtain ⟨hard,checkedHard,c1,h1,c2,h2,c3,h3,c4,h4,c5,h5,m0,hm0,m1,hm1,m2,hm2,m3,hm3,rfl⟩ := computed
  have hardLaw : Simd.Agrees Simd.words half
      (evenColumns (FiniteSieve.step Grid.Q terminalHigh g oldWords.hard)) hard :=
    evenHardStage_agrees Simd.words_correct parity (by omega) top hardRead checkedHard
  let input := registers coordinate base old hard c1 c2 c3 c4 c5
  have reads : PackedProgram.StageReads (fun r i => digit (input r) i) (half+1) g oldWords baseWords
      (FiniteSieve.step Grid.Q terminalHigh g oldWords.hard) := by
    constructor
    · constructor
      · intro i live
        obtain ⟨positive,negative⟩ := hardRead i (Nat.le_of_lt_succ live)
        exact ⟨positive.symm,negative.symm⟩
      · intro j channel i live up
        have saved := marksRead j channel i (Nat.le_of_lt_succ live) up
        interval_cases j <;> cases up <;> exact saved
    · intro i live
      exact (baseRead i (Nat.le_of_lt_succ live)).1.symm
    · intro i live
      exact hardRegisters (words:=FiniteSieve.step Grid.Q terminalHigh g oldWords.hard) hardLaw
        (Nat.le_of_lt_succ live)
    · intro j small i live
      have positive : oldWords.hard.pos (2*i)=(digit old.hard.a i:ℤ) :=
        (hardRead i (Nat.le_of_lt_succ live)).1
      rw [positive,packed_positive_term]
      interval_cases j
      · exact congrArg Int.ofNat (checkedMulDiv_get h1 live)
      · exact congrArg Int.ofNat (checkedMulDiv_get h2 live)
      · exact congrArg Int.ofNat (checkedMulDiv_get h3 live)
      · exact congrArg Int.ofNat (checkedMulDiv_get h4 live)
      · exact congrArg Int.ofNat (checkedMulDiv_get h5 live)
    · intro i
      change digit 0 i=0
      simp [digit]
  refine ⟨hardLaw,?_⟩
  intro m channel i here active up
  have inside := Nat.lt_succ_of_le here
  have get {m : ℕ} {saved : Pair} (channel : m < 4) (active : (m+1)*g.score ≤ 2*i)
      (check : evaluatePair (half+1) input g initial level previousWeight m=some saved) :
      view (if up then saved.a else saved.b) i=
        (oldWords.compactAdvance baseWords initial Grid.Q level previousWeight g).marks m (2*i) up := by
    simp only [evaluatePair,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at check
    obtain ⟨upper,upRead,lower,downRead,rfl⟩ := check
    have coordsAt : view (input 20) i=i := coords i here
    have both : 2*(half+1)=terminalHigh+1 := by omega
    cases up
    · exact (fastShared_get _ _ count inside coordsAt downRead).trans
        (PackedProgram.markedColumn_at reads both inside parity rebate channel active initial false)
    · exact (fastShared_get _ _ count inside coordsAt upRead).trans
        (PackedProgram.markedColumn_at reads both inside parity rebate channel active initial true)
  interval_cases m
  · exact get channel active hm0
  · exact get channel active hm1
  · exact get channel active hm2
  · exact get channel active hm3

theorem PackedStage.Agrees.covers_even {half level s : ℕ} {expected : TerminalWords} {after : PackedStage}
    (agrees : after.Agrees half level expected) (top : terminalHigh=2*half+1) (fits : s ≤ terminalHigh)
    (parity : 2 ∣ s) : CoversAt expected after.read false level s := by
  obtain ⟨i,rfl⟩ := parity
  have lane : i ≤ half := by omega
  have index : 2*i/2=i := by omega
  obtain ⟨positive,negative⟩ := agrees.hard i lane
  constructor
  · unfold PackedStage.read
    simp only [index]
    exact le_of_eq positive
  constructor
  · unfold PackedStage.read
    simp only [index]
    exact le_of_eq negative
  · intro m live
    have active := live.resolve_left (by decide : ¬false=true)
    exact ⟨by
      unfold PackedStage.read
      simp only [index]
      exact le_of_eq (agrees.marked m.val m.isLt i lane active true).symm,
      by
      unfold PackedStage.read
      simp only [index]
      exact le_of_eq (agrees.marked m.val m.isLt i lane active false).symm⟩

/-- A verified packed transition preserves the physical meaning of the completed lattice. -/
theorem PackedStage.step_sound {half coordinate n A lower level previousWeight : ℕ}
    {packedBase : Pair} {old after : PackedStage} {baseWords : Table} {g : Group} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ → ℝ}
    (top : terminalHigh=2*half+1) (count : half+1≤34176) (parity : 2∣g.score)
    (coordinates : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns baseWords) packedBase)
    (prior : (latticeFill baseWords old.read 2 previousWeight).Sound Grid.Q n A lower level initial base P w)
    (cert : Greaves.GroupCertificate Grid.Q terminalHigh B g 1)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (rebate : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (previous_le : previousWeight≤g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (baseBound : ∀ {d s},TerminalCell lower base d s → HalfJoint.hardMass Grid.Q n A d base≤baseWords.pos s)
    (computed : step half (Simd.Cache.make (half+1)) coordinate packedBase old g initial level previousWeight=some after) :
    (latticeFill baseWords after.read 2 (g.score-944)).Sound Grid.Q n A lower g.score false base (P∪B) w := by
  have hard : Simd.Agrees Simd.words half (evenColumns (latticeFill baseWords old.read 2 previousWeight).hard)
      old.hard := by
    intro i _
    have index : 2*i/2=i := by omega
    simp only [evenColumns,latticeFill,ite_eq_left (show 2∣2*i from ⟨i,rfl⟩),read,index,
      Simd.wordTable,Simd.words,and_self]
  have marks : ∀ m < 4, ∀ i ≤ half, ∀ up, view (old.word m up) i=
      (latticeFill baseWords old.read 2 previousWeight).marks m (2*i) up := by
    intro m _ i _ up
    have index : 2*i/2=i := by omega
    simp only [latticeFill,ite_eq_left (show 2∣2*i from ⟨i,rfl⟩),read,index]
  have exactStep := step_agrees top count parity rebate coordinates baseRead hard marks computed
  have physical := TerminalWords.compactAdvance_sound prior cert (by decide) disjoint primes previous rebate
    complete weights previous_le mark baseWords baseBound
  refine physical.transfer_lattice (fun s live even => exactStep.covers_even top live even) ?_ baseBound
  intro p member
  rcases Finset.mem_union.mp member with oldPrime | freshPrime
  · exact ⟨(weights p oldPrime).1,(weights p oldPrime).2.trans (Nat.cast_le.mpr previous_le)⟩
  · rw [mark p freshPrime]
    exact ⟨Nat.cast_nonneg _,le_rfl⟩

#print axioms PackedStage.step_of_parts
#print axioms PackedStage.step_agrees
#print axioms PackedStage.Agrees.covers_even
#print axioms PackedStage.step_sound

end OppermannP2.HalfTerminalQuadratic
