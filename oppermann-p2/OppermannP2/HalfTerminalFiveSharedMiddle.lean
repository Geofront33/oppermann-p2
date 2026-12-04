import OppermannP2.HalfTerminalFiveSharedTail

/-! One physical price at each address may serve several rows of the same width.
The price must come from a stage eligible in the first row that reads the address. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.Elementary (up)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def firstReaderScore (base span address : ℕ) : ℕ :=
  let skip := up (referenceAddress base 1664-address) span
  address+base+span*skip-33537

theorem firstReaderScore_le {base span j k : ℕ} (pos : 0<span)
    (domain : base+span*j≤33536) (active : 1664≤k) :
    firstReaderScore base span (referenceAddress (base+span*j) k)≤k := by
  unfold firstReaderScore
  dsimp only
  have baseDomain : base≤33536 := by omega
  have shift : referenceAddress base 1664-referenceAddress (base+span*j) k ≤ span*j := by
    unfold referenceAddress
    omega
  have skip : up (referenceAddress base 1664-referenceAddress (base+span*j) k) span≤j :=
    (ceilDiv_le_iff_le_mul pos).mpr shift
  have ordered := Nat.mul_le_mul_left span skip
  unfold referenceAddress at ordered ⊢
  omega

structure SharedMiddle (limits : ℕ → Limits) (base span first past cap : ℕ) where
  stage : ℕ → ℕ
  ceiling : ℕ → ℕ
  receipt : ∀ a, first≤a → a<past →
    stage a≤cap ∧ stageLevel (stage a)≤firstReaderScore base span a ∧
      (limits (stage a)).read span a≤ceiling a

def useSharedMiddle (lo first : ℕ) (headPrice middlePrice : ℕ → ℕ) (k : ℕ) : ℕ :=
  let address := referenceAddress lo k
  if first≤address then middlePrice address else headPrice k

theorem checkRowThrough_of_sharedMiddle_and_tail
    {i j base span first cap : ℕ} {limits : ℕ → Limits}
    (live : i<442) (within : cap≤WitnessMap.horizon)
    (left : rowLeft i=base+span*j) (rowSpan : rowRight i-rowLeft i=span)
    (middle : SharedMiddle limits base span first (sharedStart span) cap)
    (tail : SharedTail limits span cap)
    (headFee headStage : ℕ → ℕ)
    (head : ∀ k, 1664≤k → k<rowRight i-416 → referenceAddress (rowLeft i) k<first →
      headStage k≤cap ∧ rowClaim (rowLeft i) (rowRight i) k headFee headStage limits) :
    checkRowThrough (rowLeft i) (rowRight i) cap
      (useSharedTail (rowLeft i) (rowRight i)
        (useSharedMiddle (rowLeft i) first headFee (fun a => up (middle.ceiling a) (rowRight i-416)))
        (fun a => up (tail.ceiling a) (rowRight i-416)))
      (useSharedTail (rowLeft i) (rowRight i)
        (useSharedMiddle (rowLeft i) first headStage middle.stage) tail.stage) limits=true := by
  apply List.all_eq_true.mpr
  intro k member
  obtain ⟨active,offset⟩ := List.mem_range'_1.mp member
  have below : k<rowRight i-416 := by omega
  apply decide_eq_true
  let a := referenceAddress (rowLeft i) k
  have ⟨lower,order,upper,_⟩ := row_shape live
  have heightPos : 0<rowRight i-416 := by omega
  have claimOfCeiling (q bound : ℕ) (used : q≤cap) (eligible : stageLevel q≤k)
      (offer : (limits q).read span a≤bound) :
      q≤cap ∧ rowClaim (rowLeft i) (rowRight i) k
        (fun _ => up bound (rowRight i-416)) (fun _ => q) limits := by
    have rounded : bound≤up bound (rowRight i-416)*(rowRight i-416) := by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul heightPos).mp (le_refl _)
    have roundedInt : (bound:ℤ) ≤ ((up bound (rowRight i-416)*(rowRight i-416):ℕ):ℤ) := by
      exact_mod_cast rounded
    have atWidth : (limits q).read (rowRight i-rowLeft i) a ≤
        ((up bound (rowRight i-416)*(rowRight i-416):ℕ):ℤ) := by
      rw [rowSpan]
      exact offer.trans roundedInt
    exact rowClaim_of_receipt (i := i) (k := k) (cap := cap) (limits := limits)
      (fee := fun _ => up bound (rowRight i-416)) (stage := fun _ => q)
      live within active below used (fun _ => eligible) atWidth
  by_cases late : sharedStart (rowRight i-rowLeft i)≤a
  · have lateAddress : sharedStart span≤a := by simpa only [rowSpan] using late
    obtain ⟨score,physical⟩ := sharedTail_address live below late
    rw [rowSpan] at physical
    obtain ⟨used,offer⟩ := tail.receipt a lateAddress physical
    have topScore : stageLevel WitnessMap.horizon=7921 := by
      rw [stageLevel_eq_layout (by decide)]
      decide
    have eligible : stageLevel (tail.stage a)≤k := by
      have before := stageLevel_mono (used.trans within)
      rw [topScore] at before
      exact before.trans score
    simpa only [a,useSharedTail,ite_eq_left late,rowClaim] using
      claimOfCeiling _ _ used eligible offer
  · by_cases shared : first≤a
    · have belowMiddle : a<sharedStart span := by
        simpa only [rowSpan] using Nat.lt_of_not_ge late
      obtain ⟨used,eligible,offer⟩ := middle.receipt a shared belowMiddle
      have widths := (row_shape live).2.2.2
      have pos : 0<span := by omega
      have baseDomain : base+span*j≤33536 := by omega
      have firstReader : firstReaderScore base span a≤k := by
        simpa only [a,left] using firstReaderScore_le pos baseDomain active
      simpa only [a,useSharedTail,ite_eq_right late,useSharedMiddle,ite_eq_left shared,rowClaim] using
        claimOfCeiling _ _ used (eligible.trans firstReader) offer
    · have own := head k active below (Nat.lt_of_not_ge shared)
      simpa only [a,useSharedTail,ite_eq_right late,useSharedMiddle,ite_eq_right shared,rowClaim] using own

#print axioms firstReaderScore_le
#print axioms checkRowThrough_of_sharedMiddle_and_tail

end OppermannP2.HalfTerminalFive
