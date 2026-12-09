import CoupledMarkedPayment
import CoupledStoppedRows
import StoppedRun

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords
open LegendreP2.Joint.Packed (view)
open HalfTerminalQuadratic Shared
open CoupledSingleton Route
open private physicalAddress_add from CoupledMarkedPayment

def stoppedPageStart (band : QuoteBand) (page : ℕ) : ℕ := band.first+128*page

def stoppedPageSize (band : QuoteBand) (page : ℕ) : ℕ := min 128 (band.past-stoppedPageStart band page)

def stoppedPageCount (band : QuoteBand) : ℕ := (band.past-band.first+127)/128

def checkTwoOffers (b : Budget) (seed endpoint : State) (fee : ℕ→ℕ) (band : QuoteBand) (page : ℕ) : Bool :=
  let start := stoppedPageStart band page
  let length := stoppedPageSize band page
  let address := physicalAddress b start
  let ordinarySeed := ShiftRuns.slice address length seed.hard.a
  let ordinaryStopped := ShiftRuns.slice address length endpoint.hard.a
  let marks := denseMarkPage address length endpoint.mark.up
  (List.range length).all fun i =>
    let fromSeed := (((b.hi-400:ℕ):ℤ)-(start+i:ℕ))*digit ordinarySeed i
    let stopped := view marks i+((b.hi-b.lo+(round32 (address+i)-(address+i)):ℕ):ℤ)*digit ordinaryStopped i
    decide (min fromSeed (if band.stage=0 then fromSeed else stopped) ≤ (((b.hi-400)*fee (start+i):ℕ):ℤ))

theorem checkTwoOffers_at {b : Budget} {seed endpoint : State} {fee : ℕ→ℕ} {band : QuoteBand} {page i : ℕ}
    (live : i<stoppedPageSize band page) (accepted : checkTwoOffers b seed endpoint fee band page=true) :
    let score := stoppedPageStart band page+i
    min (Route.rawOffer b seed.frame 0 score)
      (Route.rawOffer b (if band.stage=0 then seed.frame else endpoint.frame) band.stage score) ≤
        (((b.hi-400)*fee score:ℕ):ℤ) := by
  unfold checkTwoOffers at accepted
  have check := of_decide_eq_true (List.all_eq_true.mp accepted i (List.mem_range.mpr live))
  dsimp only at check ⊢
  rw [ShiftRuns.slice_digit live, ShiftRuns.slice_digit live, denseMarkPage_round_view live,
    ←physicalAddress_add] at check
  by_cases initial : band.stage=0
  · simpa only [Route.rawOffer, initial, ite_true, State.frame, frameOf, denseTable, hardWords] using check
  · simpa only [Route.rawOffer, ite_true, ite_eq_right initial, State.frame, frameOf, denseTable, hardWords] using check

theorem paidBand_of_pages {b : Budget} {seed endpoint : State} {fee : ℕ→ℕ} {band : QuoteBand} {last : ℕ}
    {frames : ℕ→Frame} (seedExact : frames 0=seed.frame)
    (frameExact : frames band.stage=(if band.stage=0 then seed.frame else endpoint.frame))
    (saved : band.stage≤last) (start : Restart.level 128 band.stage≤band.first)
    (room : 2*Restart.level 128 band.stage≤b.hi+400)
    (checked : (List.range (stoppedPageCount band)).all (checkTwoOffers b seed endpoint fee band)=true) :
    PaidBand b frames last fee band := by
  refine ⟨saved,start,room,?_⟩
  intro k first past
  let page := (k-band.first)/128
  let index := (k-band.first)%128
  have pageLive : page<stoppedPageCount band := by unfold page stoppedPageCount; omega
  have indexLive : index<stoppedPageSize band page := by
    unfold index page stoppedPageSize stoppedPageStart
    rw [Nat.lt_min]
    omega
  have score : stoppedPageStart band page+index=k := by unfold stoppedPageStart page index; omega
  have pay := checkTwoOffers_at indexLive (List.all_eq_true.mp checked page (List.mem_range.mpr pageLive))
  rw [seedExact,frameExact]
  simpa only [score] using pay

#print axioms paidBand_of_pages

end OppermannP2.CoupledLattice.Packed
