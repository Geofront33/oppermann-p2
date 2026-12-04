import OppermannP2.HalfTerminalQuadraticPackedUnitTruncation
import OppermannP2.HalfTerminalQuadraticHardVerified
import OppermannP2.HalfTerminalQuadraticStepCheck
import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! The actual score-1601 order-three lower candidate, across both parities. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.Stage1601

open Lean Elab Term LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (bias view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get fastShared_get)
open PackedProgram (slot)
open Pilot (firstMarked firstMarkedPrimes)
open private readWords from OppermannP2.HalfTerminalFiveFeeWords
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic
open private foldMin_le_member from OppermannP2.HalfTerminalQuadraticStepCheck

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
noncomputable section

abbrev count : ℕ := 34176

private partial def packedWord (raw : ByteArray) (offset start len : ℕ) : ℕ :=
  if len=0 then 0
  else if len=1 then
    let u := readWords raw offset 8 start 1
    if u<2^63 then bias+u else bias+u-2^64
  else
    let half := len/2
    packedWord raw offset start half +
      (packedWord raw offset (start+half) (len-half) <<< (160*half))

elab "unitCandidateColumn%" column:num : term => do
  let some directory := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing packed unit candidate source directory"
  let path := directory / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/odd-choice-pilot/unit-candidate" /
    "unit-first-candidate.bin"
  let raw ← IO.FS.readBinFile path
  unless raw.size=5*8*count && column.getNat<5 do throwError "invalid packed unit candidate column"
  return mkRawNatLit (packedWord raw (column.getNat*8*count) 0 count)

elab "checkUnitCandidate%" label:str result:term : term <= expected => do
  let word ← elabTerm result (some (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let answer := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Nat) (← instantiateMVars word)
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected answer
  let stop ← IO.monoNanosNow
  IO.println s!"Compressed unit candidate {label.getString} {(stop-start)/1000} microseconds"
  return receipt

private def seed0 : ℕ := unitCandidateColumn% 0
private def seed1 : ℕ := unitCandidateColumn% 1
private def seed2 : ℕ := unitCandidateColumn% 2
private def seed3 : ℕ := unitCandidateColumn% 3
def candidate : ℕ := unitCandidateColumn% 4

private def masks := Simd.Cache.make count

private def baseRegs : ℕ → ℕ
  | 0 => HardReplay.Through1600.output.a
  | 1 => HardReplay.Through1600.output.b
  | 20 => coords
  | _ => 0

private def seedRegs : ℕ → ℕ
  | 5 => seed0
  | 6 => seed1
  | 9 => seed2
  | 10 => seed3
  | 20 => coords
  | _ => 0

private theorem ready0 :
    PackedCache.evaluateShared count masks baseRegs (seedExpr 0 false)=some seed0 :=
  checkUnitCandidate% "seed 0" seed0
private theorem ready1 :
    PackedCache.evaluateShared count masks baseRegs (seedExpr 1 true)=some seed1 :=
  checkUnitCandidate% "seed 1" seed1
private theorem ready2 :
    PackedCache.evaluateShared count masks baseRegs (seedExpr 2 false)=some seed2 :=
  checkUnitCandidate% "seed 2" seed2
private theorem ready3 :
    PackedCache.evaluateShared count masks baseRegs (seedExpr 3 true)=some seed3 :=
  checkUnitCandidate% "seed 3" seed3

theorem packed_checked :
    PackedCache.evaluateShared count masks seedRegs (accumulated firstMarked false 0 3)=some candidate :=
  checkUnitCandidate% "order-three lower" candidate

private theorem seed_read {j s : ℕ} (fit : s<count) (layer : j≤3) :
    view (seedRegs (slot j (flip false j))) s=(TerminalWords.seed HardReplay.base).marks j s (flip false j) := by
  have raw (m : ℕ) (up : Bool) {out : ℕ}
      (ready : PackedCache.evaluateShared count masks baseRegs (seedExpr m up)=some out) :
      view out s=(TerminalWords.seed HardReplay.base).marks m s up := by
    rw [masks,PackedCache.evaluateShared_eq] at ready
    have evaluated := fastShared_get baseRegs (seedExpr m up) (by decide) fit (coords_get fit) ready
    exact evaluated.trans (seed_at (base:=HardReplay.base) rfl rfl up)
  interval_cases j
  · exact raw 0 false ready0
  · exact raw 1 true ready1
  · exact raw 2 false ready2
  · exact raw 3 true ready3

theorem candidate_at {s : ℕ} (space : s+3*1601≤terminalHigh) :
    truncationAvailable firstMarked s 0 3 false ∧
    view candidate s=(TerminalWords.seed HardReplay.base).truncated HardReplay.base true false
      Grid.Q 0 s 0 3 firstMarked ((TerminalWords.seed HardReplay.base).correction Grid.Q s 0 3 firstMarked) := by
  have hasLayers : 3 ≤ stageDegree firstMarked s := by
    change 3 ≤ min 5 (min 4 ((34047-s)/1601))
    unfold terminalHigh at space
    exact le_min (by decide) (le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega)))
  have noGap : ((4:ℕ):ℤ)*(firstMarked.score-944:ℕ)≤channelResidual s 0 := by
    change (4:ℤ)*657≤33065-(s:ℤ)+944*0
    unfold terminalHigh at space
    omega
  refine ⟨⟨hasLayers,by decide,fun _ h => (not_lt_of_ge noGap h).elim⟩,?_⟩
  have ready := packed_checked
  rw [masks,PackedCache.evaluateShared_eq] at ready
  have live : s<count := by
    change s<34176
    unfold terminalHigh at space
    omega
  refine (fastShared_get seedRegs _ (by decide) live (coords_get live) ready).trans ?_
  apply accumulated_at
  · intro j hj
    have fits : s+j*firstMarked.score<count := by
      change s+j*1601<34176
      unfold terminalHigh at space
      omega
    simpa only [Nat.zero_add,view] using seed_read fits hj
  · change s+3*1601<34176
    unfold terminalHigh at space
    omega
  · decide
  · unfold TerminalWords.correction
    rw [ite_eq_left (by decide : 3<firstMarked.size)]
    rw [max_eq_left (sub_nonpos.mpr noGap),zero_mul]

theorem physical_candidate {n A lo hi d s : ℕ} {w : ℕ→ℝ}
    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n)
    (weights : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (cell : TerminalCell lo ((5793:ℕ).primesBelow∪firstMarkedPrimes) d s)
    (reachable : 1601 ≤ s) (space : s+3*1601≤terminalHigh) :
    signed Grid.Q n A d (jointWeight n A (5793:ℕ).primesBelow firstMarkedPrimes w
      (channelResidual s 0)) false ≤ view candidate s := by
  have lower := (HardReplay.physical_mark1601 (A:=A) large fits band weights).marked
    (m:=0) cell (by decide) (Or.inr (by simpa using reachable)) false
  refine lower.trans ?_
  obtain ⟨allowed,value⟩ := candidate_at space
  apply Int.cast_le.mpr
  rw [value]
  simp only [HardReplay.mark1601,TerminalWords.advance,nextMark.eq_1,localMark]
  apply foldMin_le_member
  apply List.mem_append_left
  unfold truncationOffers
  have inRange : 3 ∈ List.range (stageDegree firstMarked s+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le allowed.1)
  exact List.mem_map.mpr ⟨3,List.mem_filter.mpr ⟨inRange,decide_eq_true allowed⟩,rfl⟩

#print axioms packed_checked
#print axioms candidate_at
#print axioms physical_candidate

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitTruncation.Stage1601
