import OppermannP2.HalfTerminalQuadraticLatePackedHead
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan

/-! An existing receipt supplies the whole state. New head observations evaluate its two required words. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2.FiniteSieve
open Rebate800Schedule (group)
open private evalHighFull from OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
open private evalColumnQ evalMarksQ from OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
open private evalPair_read zeroPair from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

noncomputable section

def archivedHeadStep (j : ℕ) (previous : PackedState) (recipe : FullQuadraticPlan) : Option (ℕ×ℕ) := do
  let hard ← Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords
  let high ← evalHighFull j previous recipe
  let marked ← evalColumnQ j previous hard high recipe.quadratic 0 zeroPair true
  return (hard.a,marked)

theorem archivedHeadStep_of_run {j : ℕ} {previous result : PackedState} {recipe : FullQuadraticPlan}
    (accepted : runStepFullQuadratic j previous recipe=some result) :
    archivedHeadStep j previous recipe=some (result.hardWords.a,result.marks 0 true) := by
  unfold runStepFullQuadratic at accepted
  split at accepted
  · contradiction
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨hard,hardCheck,high,highCheck,marks,markCheck,rfl⟩ := accepted
    simp only [evalMarksQ,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at markCheck
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := markCheck
    have first := evalPair_read ha true
    simp only [signedWord,ite_true] at first
    simp only [archivedHeadStep,bind,pure,hardCheck,highCheck,first,Option.bind_some,FourPairs.word,signedWord,ite_true]

def LateHeadReads.acceptsPair (reads : LateHeadReads) (words : ℕ×ℕ) : Bool :=
  decide ((SimdWords.drop words.1 reads.start &&& reads.mask)=reads.hard ∧
    (SimdWords.drop words.2 reads.start &&& reads.mask)=reads.marked)

theorem LateHeadReads.acceptsPair_stock (reads : LateHeadReads) (words : PackedState) :
    reads.acceptsPair (words.hardWords.a,words.marks 0 true) = reads.accepts words := rfl

#print axioms archivedHeadStep_of_run

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
