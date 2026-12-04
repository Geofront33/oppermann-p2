import OppermannP2.HalfTerminalQuadraticRebate800FeeRoutes

/-! Read several fee requests from the same physical address to their right. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints

open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (count level recordedStage State)
open Rebate800FeeData (fees)
open Rebate800SharedReads (Demand commonCap offer_le_of_common)

set_option Elab.async false

def delta (i : Fin 544) (k endpoint : ℕ) : ℕ := endpoint-feeAddress (rowLo i) k 0

def headDemand (i : Fin 544) (k endpoint : ℕ) : Demand :=
  ⟨rowHi i-rowLo i+delta i k endpoint, trimAt i*(fees i k+667)⟩

theorem address_eq {i : Fin 544} {k endpoint : ℕ} (ordered : feeAddress (rowLo i) k 0≤endpoint) :
    feeAddress (rowLo i) k (delta i k endpoint)=endpoint := by
  simp only [delta,feeAddress,Nat.add_zero] at *
  omega

theorem raw_of_common {words : TerminalWords} {i : Fin 544} {k endpoint : ℕ}
    {first : Demand} {rest : List Demand} (used : headDemand i k endpoint ∈ first::rest)
    (checked : rawOffer words endpoint 1 ≤ commonCap (words.hard.pos endpoint) first rest) :
    rawOffer words endpoint (rowHi i-rowLo i+delta i k endpoint) ≤ (trimAt i*(fees i k+667):ℕ) :=
  offer_le_of_common used checked

theorem read_at_endpoint {n A slot k endpoint : ℕ} {guard : ℕ} {i : Fin 544} {words : TerminalWords}
    (slotFits : slot≤count) (levelFits : level (recordedStage slot)≤k)
    (physical : State n A (rowLo i) slot words) (ordered : feeAddress (rowLo i) k 0≤endpoint)
    (fits : delta i k endpoint≤512)
    (quoted : rawOffer words endpoint (rowHi i-rowLo i+delta i k endpoint) ≤ (trimAt i*(fees i k+guard):ℕ)) :
    ∃ j offset state, j≤count ∧ level (recordedStage j)≤k ∧ offset≤512 ∧ State n A (rowLo i) j state ∧
      rawOffer state (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*(fees i k+guard):ℕ) := by
  refine ⟨slot,delta i k endpoint,words,slotFits,levelFits,fits,physical,?_⟩
  rw [address_eq ordered]
  exact quoted

structure Endpoint where
  address : ℕ
  hard : ℤ
  mark : ℤ

def Endpoint.Agrees (e : Endpoint) (words : TerminalWords) : Prop :=
  words.hard.pos e.address=e.hard ∧ words.marks 0 e.address true=e.mark

structure Table where
  first : ℕ
  wideIndices : ℕ
  unitIndices : ℕ
  size : ℕ
  addresses : ℕ
  hardWords : ℕ
  markedWords : ℕ

private def signedWord (word index : ℕ) : ℤ :=
  let lane : ℕ := (word >>> (64*index)) % 2^64
  if lane<2^63 then (lane:ℤ) else (lane:ℤ)-2^64

def Table.pointAt (table : Table) (j : ℕ) : Endpoint :=
  ⟨(table.addresses >>> (16*j)) % 65536,signedWord table.hardWords j,signedWord table.markedWords j⟩

def Table.points (table : Table) : Array Endpoint := (Array.range table.size).map table.pointAt

def Table.index (table : Table) (i : Fin 544) (k : ℕ) : ℕ :=
  let s := feeAddress (rowLo i) k 0
  let lookup := if i.val<416 then table.wideIndices else table.unitIndices
  (lookup >>> (16*(s-table.first))) % 65536

def Table.endpoint (table : Table) (i : Fin 544) (k : ℕ) : Option Endpoint :=
  let index := table.index i k
  if index<table.size then some (table.pointAt index) else none

def Table.fits (table : Table) (i : Fin 544) (k : ℕ) : Bool :=
  match table.endpoint i k with
  | none => false
  | some point => decide (feeAddress (rowLo i) k 0≤point.address ∧ delta i k point.address≤512 ∧
      point.mark+((headDemand i k point.address).span:ℤ)*point.hard≤(headDemand i k point.address).cap)

theorem Table.fits_sound {n A slot k : ℕ} {i : Fin 544} {table : Table} {words : TerminalWords}
    (slotFits : slot≤count) (levelFits : level (recordedStage slot)≤k)
    (physical : State n A (rowLo i) slot words) (same : ∀ point ∈ table.points, point.Agrees words)
    (checked : table.fits i k=true) :
    ∃ j offset state, j≤count ∧ level (recordedStage j)≤k ∧ offset≤512 ∧ State n A (rowLo i) j state ∧
      rawOffer state (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*(fees i k+667):ℕ) := by
  cases h : table.endpoint i k with
  | none => simp [fits,h] at checked
  | some point =>
    simp only [fits,h,decide_eq_true_eq] at checked
    obtain ⟨ordered,offsetFits,bound⟩ := checked
    have used : point ∈ table.points := by
      unfold endpoint at h
      dsimp only at h
      by_cases live : table.index i k<table.size
      · rw [if_pos live] at h
        rw [←Option.some.inj h]
        exact Array.mem_map.mpr ⟨_,Array.mem_range.mpr live,rfl⟩
      · simp only [if_neg live,reduceCtorEq] at h
    obtain ⟨hard,mark⟩ := same point used
    apply read_at_endpoint slotFits levelFits physical ordered offsetFits
    unfold rawOffer
    rw [hard,mark]
    exact bound

#print axioms raw_of_common
#print axioms read_at_endpoint
#print axioms Table.fits_sound

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints
