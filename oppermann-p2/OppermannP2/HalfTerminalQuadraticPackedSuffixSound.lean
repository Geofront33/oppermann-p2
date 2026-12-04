import OppermannP2.HalfTerminalQuadraticPackedSuffixStep
import OppermannP2.HalfTerminalQuadraticPackedSuffixHard
import OppermannP2.HalfTerminalQuadraticPackedSuffixWords

/-! Correctness of a packed transition restricted to the retained addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (Expr bias view)
open LegendreP2.Joint.Terminal.Machine (fastShared unitValue)
open PackedProgram (slot)
open private packed_positive_term from OppermannP2.HalfTerminalQuadraticPackedRun

set_option Elab.async false
set_option maxRecDepth 16000
attribute [local irreducible] FiniteSieve.step

/-- Saved words agree at the retained absolute addresses. -/
structure PackedStage.AgreesFrom (offset half level : ℕ) (expected : TerminalWords)
    (after : PackedStage) : Prop where
  hard : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) expected.hard)) after.hard
  marked : ∀ m < 4, ∀ i ≤ half, (m+1)*level ≤ 2*(offset+i) → ∀ up,
    view (after.word m up) i=expected.marks m (2*(offset+i)) up

private theorem suffixParts {offset half coordinate : ℕ} {base : Pair}
    {old after : PackedStage} {g : Group} {initial : Bool} {level previousWeight : ℕ}
    {transform : Expr → Expr}
    (computed : PackedStage.stepSuffixWith transform offset half coordinate base old g initial level previousWeight=some after) :
    ∃ c1 c2 c3 c4 c5,
      evenHardStage Simd.words half g old.hard=some after.hard ∧
      checkedMulDiv (half+1) old.hard.a (g.high 1) true=some c1 ∧
      checkedMulDiv (half+1) old.hard.a (g.high 2) true=some c2 ∧
      checkedMulDiv (half+1) old.hard.a (g.high 3) true=some c3 ∧
      checkedMulDiv (half+1) old.hard.a (g.high 4) true=some c4 ∧
      checkedMulDiv (half+1) old.hard.a (g.high 5) true=some c5 ∧
      ∀ m < 4, ∀ up,
        fastShared (half+1) (PackedStage.registers coordinate base old after.hard c1 c2 c3 c4 c5)
          (transform (suffixExpr offset (PackedProgram.markedColumn (offset+(half+1)) g initial up level previousWeight m)))
          =some (after.word m up) := by
  simp only [PackedStage.stepSuffixWith,PackedStage.stepWith,Simd.Cache.words_eq,Simd.leanWords_eq,
    Simd.Cache.mulDiv_eq,mulDiv80_eq,PackedCache.evaluateShared_eq,
    bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at computed
  obtain ⟨hard,checkedHard,c1,h1,c2,h2,c3,h3,c4,h4,c5,h5,
    p0,hp0,p1,hp1,p2,hp2,p3,hp3,rfl⟩ := computed
  obtain ⟨u0,hu0,l0,hl0,rfl⟩ := hp0
  obtain ⟨u1,hu1,l1,hl1,rfl⟩ := hp1
  obtain ⟨u2,hu2,l2,hl2,rfl⟩ := hp2
  obtain ⟨u3,hu3,l3,hl3,rfl⟩ := hp3
  refine ⟨c1,c2,c3,c4,c5,checkedHard,h1,h2,h3,h4,h5,?_⟩
  intro m channel up
  interval_cases m <;> cases up
  · exact hl0
  · exact hu0
  · exact hl1
  · exact hu1
  · exact hl2
  · exact hu2
  · exact hl3
  · exact hu3

private theorem hardReadFrom {offset half j : ℕ} {table : Table} {packed : Pair}
    (agrees : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) table)) packed)
    (first : offset ≤ j) (last : j < offset+(half+1)) :
    (digit packed.a (j-offset):ℤ)=table.pos (2*j) ∧ -(digit packed.b (j-offset):ℤ)=table.neg (2*j) := by
  have values : table.pos (2*offset+2*(j-offset))=(digit packed.a (j-offset):ℤ) ∧
      table.neg (2*offset+2*(j-offset))=-(digit packed.b (j-offset):ℤ) :=
    agrees (j-offset) (by omega)
  rw [show 2*offset+2*(j-offset)=2*j by omega] at values
  exact ⟨values.1.symm,values.2.symm⟩

set_option maxHeartbeats 750000 in
theorem PackedStage.stepSuffixWith_agrees {offset half coordinate : ℕ} {base : Pair}
    {old after : PackedStage} {baseWords : Table} {oldWords : TerminalWords}
    {g : Group} {initial : Bool} {level previousWeight : ℕ} {transform : Expr → Expr}
    (scalar : ∀ {i}, i < half+1 → ∀ regs e, unitValue regs (half+1) i (transform e)=unitValue regs (half+1) i e)
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176)
    (parity : 2 ∣ g.score) (rebate : 944 ≤ g.score)
    (coords : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) base)
    (hardRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) oldWords.hard)) old.hard)
    (marksRead : ∀ m < 4, ∀ i ≤ half, ∀ up,
      view (old.word m up) i=oldWords.marks m (2*(offset+i)) up)
    (computed : stepSuffixWith transform offset half coordinate base old g initial level previousWeight=some after) :
    after.AgreesFrom offset half g.score (oldWords.compactAdvance baseWords initial Grid.Q level previousWeight g) := by
  obtain ⟨c1,c2,c3,c4,c5,checkedHard,h1,h2,h3,h4,h5,marked⟩ := suffixParts computed
  let updated := FiniteSieve.step Grid.Q terminalHigh g oldWords.hard
  have hardLaw : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) updated)) after.hard := by
    unfold updated
    rw [top]
    exact evenHardStage_suffix_agrees Simd.words_correct parity (by omega) hardRead checkedHard
  let input := registers coordinate base old after.hard c1 c2 c3 c4 c5
  let env (r i : ℕ) := digit (input r) (i-offset)
  have hardReads (j : ℕ) (first : offset ≤ j) (last : j < offset+(half+1)) :
      (env 2 j:ℤ)=oldWords.hard.pos (2*j) ∧ -(env 3 j:ℤ)=oldWords.hard.neg (2*j) :=
    hardReadFrom hardRead first last
  have markReads (m : ℕ) (channel : m < 4) (j : ℕ) (first : offset ≤ j)
      (last : j < offset+(half+1)) (up : Bool) :
      (env (slot m up) j:ℤ)-bias=oldWords.marks m (2*j) up := by
    have read := marksRead m channel (j-offset) (by omega) up
    rw [show 2*(offset+(j-offset))=2*j by omega] at read
    interval_cases m <;> cases up <;> exact read
  have baseReads (j : ℕ) (first : offset ≤ j) (last : j < offset+(half+1)) :
      (env 0 j:ℤ)=baseWords.pos (2*j) := by
    have read : baseWords.pos (2*offset+2*(j-offset))=(digit base.a (j-offset):ℤ) :=
      (baseRead (j-offset) (by omega)).1
    rw [show 2*offset+2*(j-offset)=2*j by omega] at read
    exact read.symm
  have updatedReads (j : ℕ) (first : offset ≤ j) (last : j < offset+(half+1)) :
      (env 12 j:ℤ)=updated.pos (2*j) ∧ -(env 13 j:ℤ)=updated.neg (2*j) :=
    hardReadFrom (table:=updated) hardLaw first last
  have corrections (j : ℕ) (degree : j < 5) (k : ℕ) (last : k < offset+(half+1)) :
      (env (14+j) k:ℤ)=addterm Grid.Q g (env 2 k) (j+1) := by
    have fit : k-offset < half+1 := by omega
    rw [packed_positive_term]
    interval_cases j
    · exact congrArg Int.ofNat (checkedMulDiv_get h1 fit)
    · exact congrArg Int.ofNat (checkedMulDiv_get h2 fit)
    · exact congrArg Int.ofNat (checkedMulDiv_get h3 fit)
    · exact congrArg Int.ofNat (checkedMulDiv_get h4 fit)
    · exact congrArg Int.ofNat (checkedMulDiv_get h5 fit)
  have zero (j : ℕ) : env 19 j=0 := by
    change digit 0 (j-offset)=0
    simp [digit]
  refine ⟨hardLaw,?_⟩
  intro m channel i live active up
  have inside : i < half+1 := by omega
  exact (fastShared_suffix_transformed_get (regs:=input) count inside (coords i live)
      (fun regs => scalar inside regs _) (marked m channel up)).trans
    (PackedProgram.markedSuffixValue (by omega) (show i < half+1 by omega) parity rebate hardReads markReads
      baseReads updatedReads corrections zero channel active initial up)

theorem PackedStage.stepSuffix_agrees {offset half coordinate : ℕ} {base : Pair}
    {old after : PackedStage} {baseWords : Table} {oldWords : TerminalWords}
    {g : Group} {initial : Bool} {level previousWeight : ℕ}
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176)
    (parity : 2 ∣ g.score) (rebate : 944 ≤ g.score)
    (coords : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) base)
    (hardRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) oldWords.hard)) old.hard)
    (marksRead : ∀ m < 4, ∀ i ≤ half, ∀ up,
      view (old.word m up) i=oldWords.marks m (2*(offset+i)) up)
    (computed : stepSuffix offset half coordinate base old g initial level previousWeight=some after) :
    after.AgreesFrom offset half g.score (oldWords.compactAdvance baseWords initial Grid.Q level previousWeight g) :=
  stepSuffixWith_agrees (transform:=id) (fun _ _ _ => rfl) top count parity rebate coords baseRead hardRead
    marksRead computed

theorem PackedStage.stepSuffixPruned_agrees {offset half coordinate : ℕ} {base : Pair}
    {old after : PackedStage} {baseWords : Table} {oldWords : TerminalWords}
    {g : Group} {initial : Bool} {level previousWeight : ℕ}
    (top : terminalHigh=2*(offset+half)+1) (count : half+1 ≤ 34176)
    (parity : 2 ∣ g.score) (rebate : 944 ≤ g.score)
    (coords : ∀ i ≤ half, view coordinate i=i)
    (baseRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) baseWords)) base)
    (hardRead : Simd.Agrees Simd.words half (evenColumns (tableSuffix (2*offset) oldWords.hard)) old.hard)
    (marksRead : ∀ m < 4, ∀ i ≤ half, ∀ up,
      view (old.word m up) i=oldWords.marks m (2*(offset+i)) up)
    (computed : stepSuffixPruned offset half coordinate base old g initial level previousWeight=some after) :
    after.AgreesFrom offset half g.score (oldWords.compactAdvance baseWords initial Grid.Q level previousWeight g) :=
  stepSuffixWith_agrees (transform:=prunePackedWindow (half+1)) prunePackedWindow_value top count parity rebate
    coords baseRead hardRead marksRead computed

#print axioms PackedStage.stepSuffix_agrees
#print axioms PackedStage.stepSuffixPruned_agrees

end OppermannP2.HalfTerminalQuadratic
