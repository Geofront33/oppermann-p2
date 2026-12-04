import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800WideRoute

/-! Reuse the same physically verified affine head tape on any score interval. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open Rebate800RightEndpoints (BandColumn Endpoint)
open Rebate800Schedule (headSlot headSlot_in headSlot_recorded_score count recordedStage level State)
open Rebate800StageReads (headAt)

set_option Elab.async false
set_option maxRecDepth 50000

private def headPage : ℕ → List BandColumn
  | 0 => ordinaryHeadBands% 1600, 128
  | 1 => ordinaryHeadBands% 1728, 128
  | 2 => ordinaryHeadBands% 1856, 128
  | 3 => ordinaryHeadBands% 1984, 128
  | 4 => ordinaryHeadBands% 2112, 128
  | 5 => ordinaryHeadBands% 2240, 128
  | 6 => ordinaryHeadBands% 2368, 128
  | 7 => ordinaryHeadBands% 2496, 128
  | 8 => ordinaryHeadBands% 2624, 128
  | 9 => ordinaryHeadBands% 2752, 128
  | 10 => ordinaryHeadBands% 2880, 128
  | 11 => ordinaryHeadBands% 3008, 128
  | 12 => ordinaryHeadBands% 3136, 128
  | 13 => ordinaryHeadBands% 3264, 128
  | 14 => ordinaryHeadBands% 3392, 128
  | 15 => ordinaryHeadBands% 3520, 128
  | 16 => ordinaryHeadBands% 3648, 128
  | 17 => ordinaryHeadBands% 3776, 128
  | 18 => ordinaryHeadBands% 3904, 128
  | 19 => ordinaryHeadBands% 4032, 128
  | 20 => ordinaryHeadBands% 4160, 128
  | 21 => ordinaryHeadBands% 4288, 128
  | 22 => ordinaryHeadBands% 4416, 128
  | 23 => ordinaryHeadBands% 4544, 128
  | 24 => ordinaryHeadBands% 4672, 128
  | 25 => ordinaryHeadBands% 4800, 128
  | 26 => ordinaryHeadBands% 4928, 128
  | 27 => ordinaryHeadBands% 5056, 128
  | 28 => ordinaryHeadBands% 5184, 128
  | 29 => ordinaryHeadBands% 5312, 128
  | 30 => ordinaryHeadBands% 5440, 128
  | 31 => ordinaryHeadBands% 5568, 128
  | 32 => ordinaryHeadBands% 5696, 128
  | 33 => ordinaryHeadBands% 5824, 128
  | 34 => ordinaryHeadBands% 5952, 128
  | 35 => ordinaryHeadBands% 6080, 128
  | 36 => ordinaryHeadBands% 6208, 128
  | 37 => ordinaryHeadBands% 6336, 128
  | 38 => ordinaryHeadBands% 6464, 128
  | 39 => ordinaryHeadBands% 6592, 128
  | 40 => ordinaryHeadBands% 6720, 128
  | 41 => ordinaryHeadBands% 6848, 128
  | 42 => ordinaryHeadBands% 6976, 128
  | 43 => ordinaryHeadBands% 7104, 128
  | 44 => ordinaryHeadBands% 7232, 128
  | 45 => ordinaryHeadBands% 7360, 128
  | 46 => ordinaryHeadBands% 7488, 128
  | 47 => ordinaryHeadBands% 7616, 128
  | 48 => ordinaryHeadBands% 7744, 128
  | 49 => ordinaryHeadBands% 7872, 128
  | 50 => ordinaryHeadBands% 8000, 128
  | 51 => ordinaryHeadBands% 8128, 65
  | _ => []

/-- This is the exact tape used by the physical scan receipts. -/
def headColumn (k : ℕ) : BandColumn :=
  let page := (k-1600)/128
  headAt (1600+128*page) (headPage page) k

def checkHeadSlice : ℕ → List BandColumn → Bool
  | _, [] => true
  | start, column :: rest =>
    (column.size == (headColumn start).size) && (column.records == (headColumn start).records) &&
      checkHeadSlice (start+1) rest

private theorem BandColumn.eq_of_fields {a b : BandColumn}
    (size : a.size=b.size) (records : a.records=b.records) : a=b := by
  cases a
  cases b
  simp_all

private theorem headSlice_loaded {start j : ℕ} {columns : List BandColumn} {column : BandColumn}
    (accepted : checkHeadSlice start columns = true) (loaded : columns[j]? = some column) :
    column = headColumn (start+j) := by
  induction columns generalizing start j with
  | nil => simp at loaded
  | cons first rest ih =>
    obtain ⟨equal, next⟩ := Bool.and_eq_true_iff.mp accepted
    cases j with
    | zero =>
      have used : first=column := Option.some.inj loaded
      have same := Bool.and_eq_true_iff.mp equal
      simpa only [Nat.add_zero, used] using
        (BandColumn.eq_of_fields (beq_iff_eq.mp same.1) (beq_iff_eq.mp same.2))
    | succ j =>
      have used : rest[j]?=some column := loaded
      simpa only [show start+1+j=start+(j+1) by omega] using ih next used

/-- A checked archived tape slice is interchangeable with the canonical tape
throughout its recorded range. This checks only the archived endpoint data. -/
theorem headAt_eq_headColumn_of_slice {start k : ℕ} {columns : List BandColumn}
    (accepted : checkHeadSlice start columns = true)
    (first : start ≤ k) (last : k < start+columns.length) :
    headAt start columns k = headColumn k := by
  have within : k-start<columns.length := by omega
  let col := columns[k-start]'within
  have loaded : columns[k-start]?=some col := List.getElem?_eq_getElem within
  simp only [headAt, ite_eq_left first, loaded, Option.getD_some]
  simpa only [Nat.add_sub_of_le first] using headSlice_loaded accepted loaded

def endpointOffer (lo hi k : ℕ) (point : Endpoint) : ℤ :=
  point.mark + ((hi-lo+(point.address-feeAddress lo k 0):ℕ):ℤ)*point.hard

/-- Once a physical endpoint is fixed, the row lower bound cancels from
the affine price. This also permits the same endpoint to serve several rows. -/
theorem endpointOffer_affine {lo hi k : ℕ} {point : Endpoint}
    (order : lo ≤ hi) (fit : lo ≤ 33536) (address : feeAddress lo k 0 ≤ point.address) :
    endpointOffer lo hi k point =
      point.mark + ((hi+point.address-(33537+k):ℕ):ℤ)*point.hard := by
  unfold endpointOffer
  congr 2
  unfold feeAddress at *
  omega

/-- A selected physical endpoint suffices. The proof does not need to replay
the search for the cheapest eligible endpoint. -/
def checkHeadQuote (lo hi k j fee : ℕ) : Bool :=
  let col := headColumn k
  let point := (col.band j).point
  decide (j < col.size ∧ feeAddress lo k 0 ≤ point.address ∧ point.address ≤ terminalHigh ∧
    endpointOffer lo hi k point ≤ ((hi-400)*fee:ℕ))

private theorem endpointOffer_iff {lo hi k fee : ℕ} {point : Endpoint}
    (order : lo ≤ hi) (fit : lo ≤ 33536) (trim : 400 ≤ hi)
    (address : feeAddress lo k 0 ≤ point.address) :
    endpointOffer lo hi k point ≤ ((hi-400)*fee:ℕ) ↔
      point.mark+((point.address:ℤ)-33137-(k:ℤ))*point.hard ≤
        ((hi:ℤ)-400)*((fee:ℤ)-point.hard) := by
  have nonnegative : 33537+k ≤ hi+point.address := by
    unfold feeAddress at address
    omega
  rw [endpointOffer_affine order fit address]
  push_cast [Nat.cast_sub nonnegative, Nat.cast_sub trim]
  constructor <;> intro estimate <;> linear_combination estimate

/-- Check the earliest address and just the more expensive of the two
height endpoints. The sign is the same for the entire interval. -/
def checkHeadBand (loFirst hiFirst hiLast k j fee : ℕ) : Bool :=
  let point := ((headColumn k).band j).point
  checkHeadQuote loFirst (if point.hard ≤ (fee:ℤ) then hiFirst else hiLast) k j fee

theorem checkHeadQuote_of_band {loFirst lo hiFirst hi hiLast k j fee : ℕ}
    (loOrder : loFirst ≤ lo) (ends : hiFirst ≤ hi ∧ hi ≤ hiLast)
    (loFirstOrder : loFirst ≤ hiFirst) (order : lo ≤ hi) (fit : lo ≤ 33536)
    (trim : 400 ≤ hiFirst) (bounded : checkHeadBand loFirst hiFirst hiLast k j fee = true) :
    checkHeadQuote lo hi k j fee = true := by
  let point := ((headColumn k).band j).point
  let test := if point.hard ≤ (fee:ℤ) then hiFirst else hiLast
  obtain ⟨inColumn, firstAddress, live, cap⟩ := of_decide_eq_true bounded
  have addr : feeAddress lo k 0 ≤ point.address := by
    dsimp only [point]
    unfold feeAddress at firstAddress ⊢
    omega
  have testOrder : loFirst ≤ test := by unfold test; split <;> omega
  have testTrim : 400 ≤ test := by unfold test; split <;> omega
  have base := (endpointOffer_iff (fee:=fee) testOrder (loOrder.trans fit) testTrim firstAddress).mp cap
  apply decide_eq_true
  refine ⟨inColumn,addr,live,(endpointOffer_iff order fit (trim.trans ends.1) addr).mpr ?_⟩
  refine base.trans ?_
  dsimp only [test]
  split
  · rename_i slope
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr slope)
    exact sub_le_sub_right (Int.ofNat_le.mpr ends.1) _
  · rename_i slope
    apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr (le_of_not_ge slope))
    exact sub_le_sub_right (Int.ofNat_le.mpr ends.2) _

theorem read_archived_head {n A lo hi k j fee : ℕ} {words : TerminalWords}
    (physical : State n A lo (headSlot k) words)
    (checks : (headColumn k).checkPoints words = true)
    (priced : checkHeadQuote lo hi k j fee = true) :
    ∃ slot offset state, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧
      feeAddress lo k offset ≤ terminalHigh ∧ State n A lo slot state ∧
      rawOffer state (feeAddress lo k offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ) := by
  obtain ⟨used,address,live,cap⟩ := of_decide_eq_true priced
  have listed : (headColumn k).band j ∈ (headColumn k).bands :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr used,rfl⟩
  exact read_at_endpoint (headSlot_in k) (headSlot_recorded_score k) physical address live
    (BandColumn.point_dominates checks listed) cap

#print axioms headAt_eq_headColumn_of_slice
#print axioms endpointOffer_affine
#print axioms checkHeadQuote_of_band
#print axioms read_archived_head

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

