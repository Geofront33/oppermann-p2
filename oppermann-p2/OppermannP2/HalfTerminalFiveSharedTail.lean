import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! The high scores of rows of the same width can share observations by physical address. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.Elementary (up)

set_option maxRecDepth 16000

def sharedStart (span : ℕ) : ℕ := if span=4 then 13138 else 15474

structure SharedTail (limits : ℕ → Limits) (span cap : ℕ) where
  stage : ℕ → ℕ
  ceiling : ℕ → ℕ
  receipt : ∀ a, sharedStart span ≤ a → a ≤ 33120+span →
    stage a≤cap ∧ (limits (stage a)).read span a ≤ ceiling a

def useSharedTail (lo hi : ℕ) (early tail : ℕ → ℕ) (k : ℕ) : ℕ :=
  let address := referenceAddress lo k
  if sharedStart (hi-lo)≤address then tail address else early k

theorem sharedTail_address {i k : ℕ} (live : i<442) (below : k<rowRight i-416)
    (late : sharedStart (rowRight i-rowLeft i)≤referenceAddress (rowLeft i) k) :
    7921≤k ∧ referenceAddress (rowLeft i) k≤33120+(rowRight i-rowLeft i) := by
  have ⟨lower,order,upper,span⟩ := row_shape live
  have startFour (four : rowRight i-rowLeft i=4) : 28320≤rowLeft i := by
    unfold rowRight at four
    unfold rowLeft at four ⊢
    split_ifs at four ⊢ <;> omega
  unfold referenceAddress at late ⊢
  refine ⟨?_, by omega⟩
  rcases span with four|sixteen
  · have start := startFour four
    rw [four] at late
    change 13138≤33536-rowLeft i+(k+1) at late
    omega
  · rw [sixteen] at late
    change 15474≤33536-rowLeft i+(k+1) at late
    omega

theorem checkRowThrough_of_sharedTail {i cap : ℕ} {limits : ℕ → Limits}
    (live : i<442) (within : cap≤WitnessMap.horizon) (tail : SharedTail limits (rowRight i-rowLeft i) cap)
    (headFee headStage : ℕ → ℕ)
    (early : ∀ k, 1664≤k → k<rowRight i-416 →
      referenceAddress (rowLeft i) k<sharedStart (rowRight i-rowLeft i) →
      headStage k≤cap ∧ rowClaim (rowLeft i) (rowRight i) k headFee headStage limits) :
    checkRowThrough (rowLeft i) (rowRight i) cap
      (useSharedTail (rowLeft i) (rowRight i) headFee (fun a => up (tail.ceiling a) (rowRight i-416)))
      (useSharedTail (rowLeft i) (rowRight i) headStage tail.stage) limits=true := by
  apply List.all_eq_true.mpr
  intro k member
  obtain ⟨active,offset⟩ := List.mem_range'_1.mp member
  have below : k<rowRight i-416 := by omega
  apply decide_eq_true
  let addr := referenceAddress (rowLeft i) k
  by_cases late : sharedStart (rowRight i-rowLeft i)≤addr
  · obtain ⟨score,physical⟩ := sharedTail_address live below late
    obtain ⟨used,receipt⟩ := tail.receipt addr late physical
    have ceilBound : tail.ceiling addr ≤ up (tail.ceiling addr) (rowRight i-416)*(rowRight i-416) := by
      have lower := (row_shape live).1
      have order := (row_shape live).2.1
      have pos : 0<rowRight i-416 := by omega
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul pos).mp le_rfl
    have startScore : stageLevel WitnessMap.horizon=7921 := by
      rw [stageLevel_eq_layout (by decide)]
      decide
    have scoreBound : stageLevel (tail.stage addr)≤k := by
      have level := stageLevel_mono (used.trans within)
      rw [startScore] at level
      exact level.trans score
    have room := (observation_geometry live used within active below).2
    dsimp only [addr] at late
    refine ⟨?_,?_⟩
    · simpa only [useSharedTail,ite_eq_left late] using used
    · unfold rowClaim
      simp only [useSharedTail,ite_eq_left late]
      exact ⟨used.trans (within.trans (by decide)),scoreBound,room,receipt.trans (by exact_mod_cast ceilBound)⟩
  · obtain ⟨used,receipt⟩ := early k active below (Nat.lt_of_not_ge late)
    dsimp only [addr] at late
    refine ⟨?_,?_⟩
    · simpa only [useSharedTail,ite_eq_right late] using used
    · simpa only [rowClaim,useSharedTail,ite_eq_right late] using receipt

#print axioms sharedTail_address
#print axioms checkRowThrough_of_sharedTail

end OppermannP2.HalfTerminalFive
