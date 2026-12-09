import CoupledPaymentDrift
import CoupledNumerators
import CoupledTwoOfferPages

/-! A packed check of a whole row of stopped offers. Every interval of
prime scores uses the seed and one checked prefix of the same recurrence. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords
open LegendreP2.Joint.Packed (bias view)
open HalfTerminalQuadratic Shared
open HalfTerminalQuadratic.SharpPacket (Prices)
open CoupledSingleton Route
open private physicalAddress_add from CoupledMarkedPayment

def seedColumns (span first length : ℕ) (s : State) : OfferColumns :=
  ⟨splat length bias, ShiftRuns.slice first length s.hard.a,
    addressPlanes length (seedDrift span first length) 0 16⟩

def markedColumns (span first length : ℕ) (s : State) : OfferColumns :=
  ⟨denseMarkPage first length s.mark.up, ShiftRuns.slice first length s.hard.a,
    addressPlanes length (stoppedDrift span first length) 0 8⟩

theorem seedColumns_at {span first length i : ℕ} {s : State}
    (spanFit : span≤128) (lenFit : length≤128) (live : i<length)
    (inRange : first+length≤33138+span+1) :
    (seedColumns span first length s).atLane i = addressOffer span 0 s.frame (first+i) := by
  have small : 33138+span-(first+i)<2^16 := by omega
  have nonneg : first+i≤33138+span := by omega
  unfold seedColumns OfferColumns.atLane addressOffer
  simp only [addressPlanes_read live (by decide : 0+16 ≤ SimdWords.width), Nat.shiftRight_zero,
    seedDrift_digit live lenFit spanFit inRange, Nat.mod_eq_of_lt small,
    ShiftRuns.slice_digit live, ite_true, view, digit_splat _ _ _ (by decide : bias<radix),
    ite_eq_left live, sub_self, zero_add, State.frame, frameOf, denseTable, hardWords]
  push_cast [Nat.cast_sub nonneg]
  ring

theorem markedColumns_at {span first length stage i : ℕ} {s : State}
    (spanFit : span≤128) (lenFit : length≤128) (live : i<length)
    (inRange : first+i+31≤34047) (started : stage≠0) :
    (markedColumns span first length s).atLane i = addressOffer span stage s.frame (first+i) := by
  have gap : round32 (first+i)-(first+i) ≤ 31 := by
    unfold round32 terminalHigh
    rw [min_eq_right (by omega)]
    omega
  have small : span+(round32 (first+i)-(first+i))<2^8 := by omega
  unfold markedColumns OfferColumns.atLane addressOffer
  simp only [addressPlanes_read live (by decide : 0+8 ≤ SimdWords.width), Nat.shiftRight_zero,
    stoppedDrift_digit live lenFit spanFit inRange, Nat.mod_eq_of_lt small,
    ShiftRuns.slice_digit live, denseMarkPage_round_view live, ite_eq_right started,
    State.frame, frameOf, denseTable, hardWords]
  ring

structure SavedState (frames : ℕ→Frame) where
  stage : ℕ
  state : State
  agrees : frames stage=state.frame

structure StoppedBand (frames : ℕ→Frame) where
  first : ℕ
  past : ℕ
  endpoint : SavedState frames

def StoppedBand.quote {frames : ℕ→Frame} (b : StoppedBand frames) : QuoteBand :=
  ⟨b.first,b.past,b.endpoint.stage⟩

def checkPackedPage {frames : ℕ→Frame} (b : Budget) (seed : State) (tape : Prices)
    (band : StoppedBand frames) (page : ℕ) : Bool :=
  let start := stoppedPageStart band.quote page
  let length := stoppedPageSize band.quote page
  let address := physicalAddress b start
  let fees := feePage tape start length
  let initial := seedColumns (b.hi-b.lo) address length seed
  let stopped := markedColumns (b.hi-b.lo) address length band.endpoint.state
  if band.endpoint.stage=0 then
    numeratorPayment length (b.hi-400) fees ((initial.offer length).getD 0) == some true &&
      (initial.offer length).isSome
  else
    eitherPayment length (b.hi-400) fees initial stopped == some true

theorem checkPackedPage_at {frames : ℕ→Frame} {b : Budget} {seed : State} {tape : Prices}
    {band : StoppedBand frames} {page i : ℕ} (geometry : RowGeometry b)
    (first : 1792≤band.first) (past : band.past≤b.hi-400)
    (seedExact : frames 0=seed.frame) (live : i<stoppedPageSize band.quote page)
    (accepted : checkPackedPage b seed tape band page=true) :
    let k := stoppedPageStart band.quote page+i
    min (rawOffer b (frames 0) 0 k) (rawOffer b (frames band.endpoint.stage) band.endpoint.stage k)
      ≤ (((b.hi-400)*tape.fee (b.hi-400) k:ℕ):ℤ) := by
  let start := stoppedPageStart band.quote page
  let length := stoppedPageSize band.quote page
  let address := physicalAddress b start
  let span := b.hi-b.lo
  have lenFit : length≤128 := min_le_left _ _
  have bandFit : start+length≤band.past := by
    have l := (show length≤band.past-start from min_le_right _ _)
    omega
  have normFit : start+length≤b.hi-400 := bandFit.trans past
  have liveFirst : 1792 ≤ start := first.trans (Nat.le_add_right _ _)
  have liveLast : start+i<b.hi-400 := by omega
  have lenRoom : address+length≤33138+span+1 := by
    have edge := seedDrift_eq_address geometry (start+length)
    rw [physicalAddress_add] at edge
    dsimp only [address, span]
    omega
  have spanFit : span≤128 := by have h := geometry.2.2.1; dsimp only [span]; omega
  have space : address+i+31≤34047 := by omega
  have seedRead := seedColumns_at (s:=seed) spanFit lenFit live lenRoom
  by_cases initial : band.endpoint.stage=0
  · have checked : numeratorPayment length (b.hi-400) (feePage tape start length)
        (((seedColumns span address length seed).offer length).getD 0)=some true :=
      eq_of_beq ((Bool.and_eq_true_iff.mp (by simpa only [checkPackedPage, ite_eq_left initial]
        using accepted)).1)
    have someSeed : ((seedColumns span address length seed).offer length).isSome=true :=
      (Bool.and_eq_true_iff.mp (by simpa only [checkPackedPage, ite_eq_left initial] using accepted)).2
    cases got : (seedColumns span address length seed).offer length with
    | none => simp [got] at someSeed
    | some word =>
      rw [got, Option.getD_some] at checked
      have bound := numeratorPayment_feePage checked liveFirst lenFit live liveLast
      rw [OfferColumns.offer_read got live, seedRead, ←physicalAddress_add] at bound
      simpa only [initial, seedExact, min_self, rawOffer_eq_addressOffer geometry, start, span] using bound
  · have checked : eitherPayment length (b.hi-400) (feePage tape start length)
        (seedColumns span address length seed) (markedColumns span address length band.endpoint.state)
          = some true :=
      eq_of_beq (by simpa only [checkPackedPage, ite_eq_right initial] using accepted)
    have bound := eitherPayment_feePage checked liveFirst lenFit live liveLast
    rw [seedRead, markedColumns_at spanFit lenFit live space initial, ←physicalAddress_add] at bound
    dsimp only
    rw [seedExact, band.endpoint.agrees, rawOffer_eq_addressOffer geometry, rawOffer_eq_addressOffer geometry]
    exact bound

def StoppedBand.check {frames : ℕ→Frame} (b : Budget) (seed : State) (tape : Prices)
    (last : ℕ) (band : StoppedBand frames) : Bool :=
  decide (1792≤band.first ∧ band.first≤band.past ∧ band.past≤b.hi-400 ∧
    band.endpoint.stage≤last ∧ Restart.level 128 band.endpoint.stage≤band.first ∧
    2*Restart.level 128 band.endpoint.stage≤b.hi+400) &&
    (List.range (stoppedPageCount band.quote)).all (checkPackedPage b seed tape band)

theorem StoppedBand.paid {frames : ℕ→Frame} {b : Budget} {seed : State} {tape : Prices}
    {last : ℕ} {band : StoppedBand frames} (geometry : RowGeometry b) (seedExact : frames 0=seed.frame)
    (checked : band.check b seed tape last=true) :
    PaidBand b frames last (tape.fee (b.hi-400)) band.quote := by
  obtain ⟨limits, checks⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨first, _, past, saved, lower, room⟩ := of_decide_eq_true limits
  refine ⟨saved,lower,room,?_⟩
  intro k begin finish
  change band.first≤k at begin
  change k<band.past at finish
  let page := (k-band.first)/128
  let i := (k-band.first)%128
  have pageLive : page<stoppedPageCount band.quote := by
    change (k-band.first)/128<(band.past-band.first+127)/128
    omega
  have indexLive : i<stoppedPageSize band.quote page := by
    change (k-band.first)%128 < min 128 (band.past-(band.first+128*((k-band.first)/128)))
    rw [Nat.lt_min]
    omega
  have score : stoppedPageStart band.quote page+i=k := by
    change band.first+128*((k-band.first)/128)+(k-band.first)%128=k
    omega
  have proof := checkPackedPage_at geometry first past seedExact indexLive
    (List.all_eq_true.mp checks page (List.mem_range.mpr pageLive))
  change min (rawOffer b (frames 0) 0 k) (rawOffer b (frames band.endpoint.stage) band.endpoint.stage k)
    ≤ (((b.hi-400)*tape.fee (b.hi-400) k:ℕ):ℤ)
  simpa only [score] using proof

def checkScoreCover : List QuoteBand → ℕ → ℕ → Bool
  | [], first, past => first == past
  | band::rest, first, past => band.first == first && checkScoreCover rest band.past past

theorem checkScoreCover_sound {bands : List QuoteBand} {first past : ℕ}
    (check : checkScoreCover bands first past=true) : coversScores bands first past := by
  induction bands generalizing first with
  | nil => exact eq_of_beq check
  | cons band rest ih =>
    obtain ⟨starts, rest⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨eq_of_beq starts, ih rest⟩

theorem paid_of_checked_bands {frames : ℕ→Frame} {b : Budget} {seed : State} {tape : Prices}
    {last : ℕ} {bands : List (StoppedBand frames)} (geometry : RowGeometry b)
    (seedExact : frames 0=seed.frame)
    (cover : coversScores (bands.map StoppedBand.quote) 1792 (b.hi-400))
    (checked : bands.all (StoppedBand.check b seed tape last)=true) :
    PaidAddresses b frames last (tape.fee (b.hi-400)) := by
  apply paid_of_geometric_bands geometry cover
  intro q present
  obtain ⟨band, member, rfl⟩ := List.mem_map.mp present
  exact band.paid geometry seedExact (List.all_eq_true.mp checked band member)

#print axioms paid_of_checked_bands

end OppermannP2.CoupledLattice.Packed
