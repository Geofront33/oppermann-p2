import OppermannP2.HalfTerminalQuadraticRebate800Routes
import OppermannP2.HalfTerminalQuadraticHeadFeeGuard

/-! Turn all read caps at one physical address into a single comparison. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800SharedReads

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Rebate800Budget (rowLo rowHi trimAt row_bounds row_cover debit square margin square_bound)
open Rebate800Schedule (count State level recordedStage)
open Cutpoints (edge)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 0

structure Demand where
  span : ℕ
  cap : ℤ
  deriving DecidableEq

def Demand.adjusted (d : Demand) (hard : ℤ) : ℤ := d.cap-((d.span:ℤ)-1)*hard

def commonCap (hard : ℤ) (first : Demand) (others : List Demand) : ℤ :=
  others.foldl (fun cap d => min cap (d.adjusted hard)) (first.adjusted hard)

private theorem foldl_min_le_initial (hard start : ℤ) (rest : List Demand) :
    rest.foldl (fun cap d => min cap (d.adjusted hard)) start ≤ start := by
  induction rest generalizing start with
  | nil => rfl
  | cons head tail ih => exact (ih _).trans (min_le_left _ _)

private theorem le_foldl_min {d : Demand} {others : List Demand} {hard start : ℤ}
    (used : d ∈ others) : others.foldl (fun cap d => min cap (d.adjusted hard)) start ≤ d.adjusted hard := by
  induction others generalizing start with
  | nil => simp at used
  | cons head tail ih =>
    rcases List.mem_cons.mp used with rfl | later
    · simp only [List.foldl_cons]
      exact (foldl_min_le_initial hard _ tail).trans (min_le_right _ _)
    · exact ih later

theorem le_adjusted_of_member {hard : ℤ} {first d : Demand} {others : List Demand}
    (used : d ∈ first::others) : commonCap hard first others ≤ d.adjusted hard := by
  rcases List.mem_cons.mp used with rfl | later
  · exact foldl_min_le_initial hard _ others
  · exact le_foldl_min later

theorem offer_le_of_common {words : TerminalWords} {address : ℕ} {first d : Demand} {others : List Demand}
    (used : d ∈ first::others)
    (checked : rawOffer words address 1 ≤ commonCap (words.hard.pos address) first others) :
    rawOffer words address d.span ≤ d.cap := by
  have cap := checked.trans (le_adjusted_of_member used)
  unfold rawOffer Demand.adjusted at cap
  unfold rawOffer
  calc
    _ = (words.marks 0 address true+((1:ℕ):ℤ)*words.hard.pos address)+
        ((d.span:ℤ)-1)*words.hard.pos address := by push_cast; ring
    _ ≤ _ := (le_sub_iff_add_le).mp cap

theorem paired_caps_iff {words : TerminalWords} {address offset : ℕ} {unit wide : ℤ} :
    (rawOffer words address (1+offset) ≤ unit ∧ rawOffer words address (4+offset) ≤ wide) ↔
    rawOffer words address (1+offset) ≤ min unit (wide-3*words.hard.pos address) := by
  rw [Rebate800Routes.widen_offer,le_min_iff,le_sub_iff_add_le]

structure ReadPoint where
  address : ℕ
  hard : ℤ
  mark : ℤ
  first : Demand
  others : List Demand

def ReadPoint.checkShared (point : ReadPoint) : Bool :=
  decide (point.mark+point.hard ≤ commonCap point.hard point.first point.others)

def ReadPoint.checkSeparate (point : ReadPoint) : Bool :=
  (point.first::point.others).all fun demand => decide (point.mark+(demand.span:ℤ)*point.hard ≤ demand.cap)

theorem ReadPoint.read {point : ReadPoint} {words : TerminalWords} {d : Demand}
    (hard : words.hard.pos point.address=point.hard) (mark : words.marks 0 point.address true=point.mark)
    (accepted : point.checkShared=true) (used : d ∈ point.first::point.others) :
    rawOffer words point.address d.span ≤ d.cap := by
  apply offer_le_of_common used
  simp only [rawOffer,hard,mark,Nat.cast_one,one_mul]
  exact of_decide_eq_true accepted

/-- A single guard costs at most 243 times its amount over either row width. -/
theorem holdsAt_of_fee_room {n guard : ℕ} (band : InFiniteScore 29504 31296 n)
    (fees : Fin 544 → ℕ → ℕ) (charge : Fin 544 → ℕ)
    (budget : ∀ i, centeredMarkingWord (trimAt i) (fees i) ≤ charge i)
    (room : ∀ i, charge i+guard*243+square i < grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i))
    (read : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ k, 1600 ≤ k → k < trimAt i →
        ∃ slot offset words,slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
          State n A (rowLo i) slot words ∧
          rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
            (trimAt i*(fees i k+guard):ℕ)) : HoldsAt n := by
  obtain ⟨i,inRow⟩ := row_cover band
  obtain ⟨lower,order,upper,span⟩ := row_bounds i
  apply holdsAt_of_terminal_mark_with_square_trim (trim:=400) lower order (by omega) (by decide) inRow
    (fun large => square_bound i large inRow) _ (room i)
  intro A side
  have live : 3200 ≤ trimAt i := by unfold trimAt; omega
  have top : trimAt i ≤ 128*242 := by unfold trimAt; omega
  have base := (centered_bank_fee_total live (fees i)).trans
    (show (centeredMarkingWord (trimAt i) (fees i):ℝ) ≤ charge i by exact_mod_cast budget i)
  have extra := CompressedTail.uniform_fee_guard (guard:=guard) top
  have total : (∑ p ∈ (Nat.primesBelow ⌈edge (trimAt i)⌉₊).filter (fun p=>5793 ≤ p),
    ((fees i (smallScore p)+guard:ℕ):ℝ)/p) ≤ ((charge i+guard*243:ℕ):ℝ) := by
    simp only [Nat.cast_add,add_div,sum_add_distrib]
    exact add_le_add base extra
  apply marked_readout_of_fee_total (fun k => fees i k+guard) total
    (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
  intro p prime rough last
  have bucket : p ∈ MarkBuckets.bucket 1600 (trimAt i) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨slot,offset,words,cycle,before,off,physical,offer⟩ := read i inRow A side (smallScore p)
    (score_members.mp bucket).2.1 ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  exact Rebate800Schedule.quote lower order upper span prime rough last cycle before off physical offer

theorem holdsAt_of_guarded_checked_routes {n guard : ℕ} (band : InFiniteScore 29504 31296 n)
    (fees : Fin 544 → ℕ → ℕ) (budget : ∀ i, centeredMarkingWord (trimAt i) (fees i) ≤ debit i)
    (fits : guard*243 < 5428115)
    (read : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ k, 1600 ≤ k → k < trimAt i →
        ∃ slot offset words,slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
          State n A (rowLo i) slot words ∧
          rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
            (trimAt i*(fees i k+guard):ℕ)) : HoldsAt n :=
  holdsAt_of_fee_room band fees debit budget (fun i =>
    (show debit i+guard*243+square i < debit i+square i+5428115 by omega).trans_le (margin i)) read

#print axioms paired_caps_iff
#print axioms ReadPoint.read
#print axioms holdsAt_of_fee_room
#print axioms holdsAt_of_guarded_checked_routes

end OppermannP2.HalfTerminalQuadratic.Rebate800SharedReads
