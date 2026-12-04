#!/usr/bin/env python3
"""Write the physical box and marking receipts for both axes of a D9 band."""

import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import sys


PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from generate_d9_compact_ledger import read_band_summary


def physical_pairs(source, span, diagonal_only):
    physical = [{} for _ in range(span)]
    with (source / 'pair-readouts.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            if row['analytic'] != '0':
                continue
            k, p, q, bill = (int(row[name]) for name in ('k', 'p', 'q', 'bill'))
            if not diagonal_only or p == q:
                physical[k][p, q] = bill
    common = []
    for phase in range(2):
        axis = physical[phase::2]
        boxes = sorted(set(axis[0]).intersection(*axis[1:]))
        common.append([(p, q, axis[0][p, q], axis[-1][p, q]) for p, q in boxes])
    return common


def physical_marks(source, rows, first_mark):
    marks = [{} for _ in rows]
    with (source / 'mark-readouts.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            if row['analytic'] == '0':
                k, i, bill = (int(row[name]) for name in ('k', 'i', 'bill'))
                marks[k][i] = bill
    for k, row in enumerate(rows):
        indices = set(range(first_mark, (row['Y']-1)//4+1))
        if set(marks[k]) != indices:
            raise ValueError(f'Physical marker tail mismatch at {row["a"]}')
    return marks


def endpoint_proofs(tag, height, word, span, cutoff, pairs):
    source = f'''private def {tag}Condition (p : Fin 2) (receipt : PhysicalReceipt) : Prop :=
  let k := {height} p
  receipt.{word} ≤ boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) receipt.box

private theorem {tag}Receipts_valid : ∀ p, ∀ receipt ∈ physicalReceipts p,
    {tag}Condition p receipt := by
  intro p
  fin_cases p
'''
    for phase, lane in enumerate(pairs):
        source += f'''  · intro receipt present
    change receipt ∈ phase{phase}Receipts at present
    simp only [phase{phase}Receipts,List.mem_cons,List.not_mem_nil,or_false] at present
'''
        if lane:
            cases = ' | '.join('rfl' for _ in lane)
            source += f'''    rcases present with {cases}
    all_goals
      unfold {tag}Condition
      decide +kernel
'''
    source += f'''

def {tag}BoxPrice (p : Fin 2) (b : ℕ×ℕ) : ℕ :=
  (((physicalReceipts p).find? fun receipt => receipt.box==b).map PhysicalReceipt.{word}).getD 0

theorem {tag}BoxPrice_sound (p : Fin 2) (b : ℕ×ℕ) :
    let k : Fin {span} := {height} p
    {tag}BoxPrice p b ≤ boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) b := by
  dsimp only
  unfold {tag}BoxPrice
  cases found : (physicalReceipts p).find? (fun receipt => receipt.box==b) with
  | none => exact Nat.zero_le _
  | some receipt =>
    have key : receipt.box=b := beq_iff_eq.mp
      (List.find?_some (p:=fun checkedReceipt : PhysicalReceipt => checkedReceipt.box==b) found)
    have valid := {tag}Receipts_valid p receipt (List.mem_of_find?_eq_some found)
    simpa only [{tag}Condition,key,Option.map_some,Option.getD_some] using valid

'''
    return source


def paid_mask_proofs(profiles, chunk_size=32):
    source = f'''private def PaidKeyMask (p : Fin 2) (i : ℕ) : Prop :=
  if h : i<{profiles} then routeKey ⟨i,h⟩ ∈ physicalKeys p → pairSliceMask p i=0 else True

private instance (p : Fin 2) (i : ℕ) : Decidable (PaidKeyMask p i) := by
  unfold PaidKeyMask
  split <;> infer_instance

private theorem paid_mask_of_block (p : Fin 2) (i : Fin {profiles}) {{start count : ℕ}}
    (checked : ∀ j : Fin count, PaidKeyMask p (start+j.val))
    (lower : start ≤ i.val) (upper : i.val < start+count) (paid : routeKey i ∈ physicalKeys p) :
    pairSliceMask p i.val=0 := by
  let j : Fin count := ⟨i.val-start,by omega⟩
  have index : start+j.val=i.val := by dsimp [j]; omega
  have valid := checked j
  rw [index] at valid
  simp only [PaidKeyMask,dite_eq_left i.isLt] at valid
  exact valid paid

'''
    blocks = [(start, min(start+chunk_size, profiles)) for start in range(0,profiles,chunk_size)]
    for start, stop in blocks:
        source += f'''private theorem paidMask{start} (p : Fin 2) :
    ∀ j : Fin {stop-start}, PaidKeyMask p ({start}+j.val) := by
  fin_cases p <;> decide +kernel

'''
    source += f'''private theorem paid_key_empty_mask (p : Fin 2) (i : Fin {profiles})
    (paid : routeKey i ∈ physicalKeys p) : pairSliceMask p i.val=0 := by
  have fit := i.isLt
'''
    for start, stop in blocks[:-1]:
        source += f'''  by_cases next{start} : i.val<{stop}
  · exact paid_mask_of_block p i (paidMask{start} p) (by omega) next{start} paid
'''
    source += f'''  exact paid_mask_of_block p i (paidMask{blocks[-1][0]} p) (by omega) (by omega) paid

'''
    return source


def mark_endpoint_proofs(span, cutoff, first, marks, stops, chunk_size=4):
    source = f'''private noncomputable def physicalMarkPart (k : Fin {span}) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k {cutoff}) 0 {cutoff} (trim k) i

private theorem physicalMarkPart_split (k : Fin {span}) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k {cutoff}) 0 {cutoff} (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

'''
    for k in sorted({0, 1, *stops}):
        length = len(marks[k])
        end = first+length
        blocks = [(start, min(chunk_size, end-start)) for start in range(first,end,chunk_size)]
        row = f'(⟨{k},by decide⟩:Fin {span})'
        for start, count in blocks:
            bill = sum(marks[k][i] for i in range(start,start+count))
            source += f'''private theorem markAt{k}Part{start} :
    physicalMarkPart {row} {start} {count} = {bill} := by decide +kernel

'''
        source += f'''private theorem markAt{k}Sound :
    (∑ i∈Icc {first} ((trim {row}-1)/4),
      FineD9.markedBitWords (tables {row} {cutoff}) 0 {cutoff} (trim {row}) i) ≤
      {sum(marks[k].values())} := by
  rw [show Icc {first} ((trim {row}-1)/4)=Ico {first} ({first}+{length}) by decide +kernel]
  change physicalMarkPart {row} {first} {length} ≤ _
'''
        for start, count in blocks[:-1]:
            source += f'  rw [physicalMarkPart_split {row} {start} {count} {end-start-count}]\n'
        if blocks:
            reductions = ','.join(f'markAt{k}Part{start}' for start,_ in blocks)
            source += f'  rw [{reductions}]\n\n'
        else:
            source += '  norm_num [physicalMarkPart]\n\n'
    for tag, left, right in [('first', 0, 1), ('last', *stops)]:
        source += f'''theorem {tag}MarkPrice_sound (p : Fin 2) :
    let k := {tag}PhysicalHeight p
    (∑ i∈Icc {first} ((trim k-1)/4),
      FineD9.markedBitWords (tables k {cutoff}) 0 {cutoff} (trim k) i) ≤ {tag}MarkPrice p := by
  fin_cases p
  · exact markAt{left}Sound
  · exact markAt{right}Sound

'''
    return source


def lean_receipts(source):
    summary = json.loads((source / 'summary.json').read_text())
    signed = json.loads((source / 'signed-chord.json').read_text())
    anchor, stop, cutoff = (summary[key] for key in ('anchor', 'upper', 'cutoff'))
    span = stop-anchor
    rows = summary['rows'][:-1]
    if span < 4 or len(rows) != span or [r['a'] for r in rows] != list(range(anchor, stop)):
        raise ValueError('The band needs two contiguous heights on each parity axis')
    if (signed['anchor'], signed['upper'], signed['cutoff']) != (anchor, stop, cutoff):
        raise ValueError('The signed receipts cover a different band')
    stem = f'AdaptiveD9CompactBand{anchor}Through{stop}'
    pairs = physical_pairs(source, span, signed.get('physical_diagonal_only', False))
    first = cutoff//4+signed['marker_columns']
    marks = physical_marks(source, rows, first)
    stops = [max(range(phase, span, 2)) for phase in range(2)]
    endpoint_marks = [[sum(marks[k].values()) for k in (phase, stops[phase])]
                      for phase in range(2)]
    costs = signed['endpoint_costs']
    endpoint_costs = [[costs[str(rows[k]['a'])]['cost'] for k in (phase, stops[phase])]
                      for phase in range(2)]
    body = f'''import OppermannP2.Analytic.{stem}.PairIndex
import OppermannP2.Analytic.{stem}.PairRoutes
import OppermannP2.Analytic.AdaptiveD9BandAxes
import OppermannP2.Analytic.AdaptiveD9BandFixedPhysical

/-! Generated by scripts/generate_d9_band_paid_receipts.py. -/

namespace OppermannP2.{stem}

open Finset HalfTable
open AdaptiveD9CompactPhysical (boxWord)
open AdaptiveD9BandAxes
open AdaptiveD9BandFixedPhysical (Fits)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

local instance : DecidableEq (ℕ×ℕ) := @instDecidableEqProd ℕ ℕ Nat.decEq Nat.decEq

structure PhysicalReceipt where
  box : ℕ×ℕ
  firstPrice : ℕ
  lastPrice : ℕ

'''
    for phase, lane in enumerate(pairs):
        packed = ',\n  '.join(f'⟨({p},{q}),{left},{right}⟩' for p,q,left,right in lane)
        body += f'''private def phase{phase}Receipts : List PhysicalReceipt :=
  [{packed}]

'''
    body += f'''def physicalReceipts (p : Fin 2) : List PhysicalReceipt :=
  if p.val=0 then phase0Receipts else phase1Receipts

private def physicalKeys (p : Fin 2) : List (ℕ×ℕ) :=
  (physicalReceipts p).map PhysicalReceipt.box

def physicalBoxes (p : Fin 2) : Finset (ℕ×ℕ) := (physicalKeys p).toFinset

def firstPhysicalHeight (p : Fin 2) : Fin {span} := lift p (first (by decide) p)

def lastPhysicalHeight (p : Fin 2) : Fin {span} := lift p (last (by decide) p)

private theorem physicalKeys_subset : ∀ p, ∀ b ∈ physicalKeys p, b ∈ boxKeys := by
  intro p
  fin_cases p <;> decide +kernel

theorem physicalBox_mem_boxKeys (p : Fin 2) {{b : ℕ×ℕ}}
    (present : b∈physicalBoxes p) : b∈boxKeys :=
  physicalKeys_subset p b (List.mem_toFinset.mp present)

theorem physicalBoxes_subset (p : Fin 2) : physicalBoxes p ⊆ boxKeys.toFinset := by
  intro b present
  exact List.mem_toFinset.mpr (physicalBox_mem_boxKeys p present)

theorem physicalBoxes_fits : ∀ p, ∀ b ∈ physicalBoxes p,
    let k := firstPhysicalHeight p
    Fits (K k) (localHeight k+1) (trim k) b := by
  intro p
  fin_cases p <;> decide +kernel

'''
    body += paid_mask_proofs(signed['pair_profiles'])
    body += f'''theorem paid_route_empty_mask (p : Fin 2) (i : Fin {signed['pair_profiles']})
    (paid : routeKey i ∈ physicalBoxes p) : pairSliceMask p i.val=0 :=
  paid_key_empty_mask p i (List.mem_toFinset.mp paid)

theorem paid_route_not_selected (p : Fin 2) (i : Fin {signed['pair_profiles']}) (sliceIndex : ℕ)
    (paid : routeKey i∈physicalBoxes p) : pairSliceSelected p i.val sliceIndex=false := by
  simp [pairSliceSelected,paid_route_empty_mask p i paid]

def firstMarkPrice (p : Fin 2) : ℕ :=
  if p.val=0 then {endpoint_marks[0][0]} else {endpoint_marks[1][0]}

def lastMarkPrice (p : Fin 2) : ℕ :=
  if p.val=0 then {endpoint_marks[0][1]} else {endpoint_marks[1][1]}

def firstSignedCost (p : Fin 2) : ℤ :=
  if p.val=0 then {endpoint_costs[0][0]} else {endpoint_costs[1][0]}

def lastSignedCost (p : Fin 2) : ℤ :=
  if p.val=0 then {endpoint_costs[0][1]} else {endpoint_costs[1][1]}

noncomputable def paidAnalyticChord (k : Fin {span}) : ℝ :=
  bandChord (by decide) (fun p => (firstSignedCost p:ℝ)) (fun p => (lastSignedCost p:ℝ)) k

theorem analyticModel_le_paidChord (model : Fin 2→ℝ→ℝ)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ firstSignedCost p)
    (right : ∀ p, model p (2*(last (by decide : 4 ≤ {span}) p).val) ≤ lastSignedCost p)
    (p : Fin 2) (j : Fin (axisLength {span} p)) :
    model p (2*j.val) ≤ paidAnalyticChord (lift p j) := by
  rw [paidAnalyticChord,bandChord_lift]
  exact convex_le_chord (by decide) model _ _ convex left right p j

'''
    body += endpoint_proofs('first', 'firstPhysicalHeight', 'firstPrice', span, cutoff, pairs)
    body += endpoint_proofs('last', 'lastPhysicalHeight', 'lastPrice', span, cutoff, pairs)
    body += mark_endpoint_proofs(span, cutoff, first, marks, stops)
    body += f'''#print axioms physicalBoxes_subset
#print axioms physicalBoxes_fits
#print axioms paid_route_not_selected
#print axioms analyticModel_le_paidChord
#print axioms firstBoxPrice_sound
#print axioms lastBoxPrice_sound
#print axioms firstMarkPrice_sound
#print axioms lastMarkPrice_sound

end OppermannP2.{stem}
'''
    return stem, body


def lean_refund_bridge(source, panel_source=None):
    summary = read_band_summary(source, panel_source)
    signed = json.loads((source / 'signed-chord.json').read_text())
    anchor, stop, cutoff = (summary[key] for key in ('anchor', 'upper', 'cutoff'))
    span = stop-anchor
    even, odd = sorted(summary['panel_heights'], key=lambda n: n % 2)
    even_width, odd_width = (4*((2*a+32)//4)+1 for a in (even,odd))
    table_start = min(193,cutoff)
    body = rf'''import OppermannP2.Analytic.AdaptiveD9CompactBand{anchor}Through{stop}.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand{anchor}Through{stop}.PhysicalMonotone
import OppermannP2.Analytic.AdaptiveD9BandPairPartition

/-! Generated by scripts/generate_d9_band_paid_receipts.py. -/

namespace OppermannP2.AdaptiveD9CompactBand{anchor}Through{stop}

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9BandAxes (phase)
open AdaptiveD9CompactPhysical (boxWord refundWord)
open AdaptiveD9CompactPairBanks (bandPrice)
open AdaptiveD9BandFixedPhysical (growth sum_boxes_grows)
open AdaptiveD9BandPairPartition (sum_paid_and_unpaid sum_routes_unpaid_le)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 12000

noncomputable section

private abbrev baseline (k : Fin {span}) := firstPhysicalHeight (phase k)

private theorem baseline_val (k : Fin {span}) : (baseline k).val=k.val%2 := rfl

private theorem width_nondecreasing : ∀ k : Fin {span}, K (baseline k)≤K k := by decide +kernel

private theorem even_readout : ∀ k : Fin {span}, localHeight k%2=0 →
    Shared{even}.Readout.shift (localHeight k) ≤ Shared{even}.Readout.shift (localHeight (baseline k)) ∧
    Shared{even}.Readout.shift (localHeight (baseline k))+K (baseline k)={even_width} := by decide +kernel

private theorem odd_readout : ∀ k : Fin {span}, localHeight k%2≠0 →
    Shared{odd}.Readout.shift (localHeight k) ≤ Shared{odd}.Readout.shift (localHeight (baseline k)) ∧
    Shared{odd}.Readout.shift (localHeight (baseline k))+K (baseline k)={odd_width} := by decide +kernel

private theorem table_order (k : Fin {span}) {{v s : ℕ}} (stage : v∈Icc {table_start} 252)
    (room : s<K (baseline k)) : tables k v false s ≤ tables (baseline k) v false s := by
  have parity : localHeight k%2=localHeight (baseline k)%2 := by
    simp only [localHeight,baseline_val]
    omega
  by_cases even : localHeight k%2=0
  · have first := parity.symm.trans even
    obtain ⟨order,width_eq⟩ := even_readout k even
    have before := Nat.add_le_add_right order s
    have live := (Nat.add_lt_add_left room _).trans_eq width_eq
    simpa only [tables,ite_eq_left even,ite_eq_left first] using panel{even}_monotone stage false _ _ before live
  · have first : localHeight (baseline k)%2≠0 := by omega
    obtain ⟨order,width_eq⟩ := odd_readout k even
    have before := Nat.add_le_add_right order s
    have live := (Nat.add_lt_add_left room _).trans_eq width_eq
    simpa only [tables,ite_eq_right even,ite_eq_right first] using panel{odd}_monotone stage false _ _ before live

attribute [local irreducible] boxWord bandPrice tables

def growingPhysicalRefund (k : Fin {span}) : ℝ :=
  let first := baseline k
  let boxes := physicalBoxes (phase k)
  (∑ b∈boxes, growth (localHeight first+1) (trim first) (localHeight k+1) (trim k) b*
    ((trim first:ℝ)*firstBoxPrice (phase k) b))-((boxes.card:ℝ)*256)*trim k

theorem growingPhysicalRefund_sound (k : Fin {span}) :
    growingPhysicalRefund k ≤
      (trim k:ℝ)*∑ b∈physicalBoxes (phase k), (boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) b:ℝ) := by
  unfold growingPhysicalRefund
  refine sum_boxes_grows (K₀:=K (baseline k)) (K:=K k) (Z:={cutoff})
    (J₀:=localHeight (baseline k)+1) (Y₀:=trim (baseline k)) (J:=localHeight k+1) (Y:=trim k)
    (tables (baseline k)) (tables k) (physicalBoxes (phase k)) (firstBoxPrice (phase k))
    (physicalBoxes_fits (phase k)) (width_nondecreasing k) ?_ ?_ ?_ ?_ ?_
  · simp only [trim,baseline_val]
    omega
  · unfold trim
    omega
  · simp only [localHeight,trim,baseline_val]
    omega
  · intro v hv s hs
    obtain ⟨lower,upper⟩ := mem_Icc.mp hv
    exact table_order k (mem_Icc.mpr ⟨by omega,upper⟩) hs
  · intro b _
    exact firstBoxPrice_sound (phase k) b

def physicalPairLower (k : Fin {span}) : ℝ :=
  let p := phase k
  if k=firstPhysicalHeight p then
    (trim k:ℝ)*∑ b∈physicalBoxes p, (firstBoxPrice p b:ℝ)
  else if k=lastPhysicalHeight p then
    (trim k:ℝ)*∑ b∈physicalBoxes p, (lastBoxPrice p b:ℝ)
  else growingPhysicalRefund k

theorem physical_pair_sum (k : Fin {span}) :
    physicalPairLower k ≤
      (trim k:ℝ)*∑ b∈physicalBoxes (phase k), (boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) b:ℝ) := by
  by_cases first : k=firstPhysicalHeight (phase k)
  · simp only [physicalPairLower,ite_eq_left first]
    apply mul_le_mul_of_nonneg_left (sum_le_sum _) (by positivity)
    intro b _
    have paid := firstBoxPrice_sound (phase k) b
    dsimp only at paid
    rw [←first] at paid
    exact_mod_cast paid
  by_cases last : k=lastPhysicalHeight (phase k)
  · simp only [physicalPairLower,ite_eq_right first,ite_eq_left last]
    apply mul_le_mul_of_nonneg_left (sum_le_sum _) (by positivity)
    intro b _
    have paid := lastBoxPrice_sound (phase k) b
    dsimp only at paid
    rw [←last] at paid
    exact_mod_cast paid
  · simpa only [physicalPairLower,ite_eq_right first,ite_eq_right last] using growingPhysicalRefund_sound k

def partitionedAnalyticCredit (k : Fin {span}) : ℕ :=
  ∑ b∈offDiagonal \ physicalBoxes (phase k),
    bandPrice {cutoff} (localHeight k) (localHeight k+1) (trim k) choices b

theorem partitioned_credit_le (k : Fin {span}) :
    (∑ b∈physicalBoxes (phase k), boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) b)+
      partitionedAnalyticCredit k ≤ credit k := by
  have paidInside : physicalBoxes (phase k) ⊆ boxKeys.toFinset := by
    intro b present
    exact List.mem_toFinset.mpr (physicalBox_mem_boxKeys (phase k) present)
  have analyticInside : offDiagonal ⊆ boxKeys.toFinset := by
    intro b present
    unfold offDiagonal at present
    exact (mem_filter.mp present).1
  unfold partitionedAnalyticCredit credit refundWord
  exact sum_paid_and_unpaid boxKeys.toFinset (physicalBoxes (phase k)) offDiagonal
    paidInside analyticInside
    (boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k))
    (bandPrice {cutoff} (localHeight k) (localHeight k+1) (trim k) choices)

theorem routed_credit_le (k : Fin {span}) :
    (∑ i : Fin {signed['pair_profiles']}, if routeKey i∈physicalBoxes (phase k) then 0
      else bandPrice {cutoff} (localHeight k) (localHeight k+1) (trim k) choices (routeKey i)) ≤
      partitionedAnalyticCredit k :=
  sum_routes_unpaid_le routeKey routeKey_injective offDiagonal (physicalBoxes (phase k))
    routeKey_mem (bandPrice {cutoff} (localHeight k) (localHeight k+1) (trim k) choices)

#print axioms growingPhysicalRefund_sound
#print axioms physical_pair_sum
#print axioms partitioned_credit_le
#print axioms routed_credit_le

end
end OppermannP2.AdaptiveD9CompactBand{anchor}Through{stop}
'''
    return body


def lean_affine_refund(source):
    summary = json.loads((source / 'summary.json').read_text())
    signed = json.loads((source / 'signed-chord.json').read_text())
    anchor, stop = summary['anchor'], summary['upper']
    span = stop - anchor
    lanes = physical_pairs(source, span, signed.get('physical_diagonal_only', False))
    rows = []
    for phase, lane in enumerate(lanes):
        first = summary['rows'][phase]
        trim, ceiling = first['Y'], first['J']
        slope = Fraction(0)
        for p, q, initial_price, _ in lane:
            gap = 4 * (ceiling - trim) - 16 * (p + q) - 2
            if gap <= 0:
                raise ValueError(f'Nonpositive initial refund gap at {first["a"]}, box {(p, q)}')
            slope += Fraction(4 * trim * initial_price, gap)
        rows.append((sum(row[2] for row in lane), sum(row[3] for row in lane), len(lane), slope//1))
    stem = f'AdaptiveD9CompactBand{anchor}Through{stop}'
    even, odd = (','.join(map(str, row)) for row in rows)
    return f'''import OppermannP2.Analytic.{stem}.PhysicalPair
import OppermannP2.Analytic.AdaptiveD9BandRefundAffine

/-! Generated by scripts/generate_d9_band_paid_receipts.py. -/

namespace OppermannP2.{stem}

open Finset
open AdaptiveD9BandAxes (phase)
open AdaptiveD9BandRefundAffine (slopeQ lower_of_slope)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private structure AffineRefundReceipt where
  initialPrice : ℕ
  terminalPrice : ℕ
  boxCount : ℕ
  slope : ℕ

private def affineRefundReceipt (p : Fin 2) : AffineRefundReceipt :=
  if p.val=0 then ⟨{even}⟩ else ⟨{odd}⟩

private theorem initialPrice_eq (p : Fin 2) :
    (affineRefundReceipt p).initialPrice=∑ b ∈ physicalBoxes p, firstBoxPrice p b := by
  fin_cases p <;> decide +kernel

private theorem terminalPrice_eq (p : Fin 2) :
    (affineRefundReceipt p).terminalPrice=∑ b ∈ physicalBoxes p, lastBoxPrice p b := by
  fin_cases p <;> decide +kernel

private theorem boxCount_eq (p : Fin 2) :
    (affineRefundReceipt p).boxCount=(physicalBoxes p).card := by
  fin_cases p <;> decide +kernel

private theorem slope_le (p : Fin 2) :
    let first := firstPhysicalHeight p
    ((affineRefundReceipt p).slope:ℚ) ≤
      slopeQ (physicalBoxes p) (localHeight first+1) (trim first) (firstBoxPrice p) := by
  fin_cases p <;> decide +kernel

noncomputable def physicalPairAffineLower (k : Fin {span}) : ℝ :=
  let p := phase k
  let first := firstPhysicalHeight p
  let receipt := affineRefundReceipt p
  if k.val=first.val then (trim k:ℝ)*receipt.initialPrice
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*receipt.terminalPrice
  else
    let steps := (localHeight k+1-trim k)-(localHeight first+1-trim first)
    (trim first*receipt.initialPrice:ℕ)+(steps*receipt.slope:ℕ)-((receipt.boxCount:ℝ)*256)*trim k

theorem physicalPairAffineLower_le (k : Fin {span}) :
    physicalPairAffineLower k ≤ physicalPairLower k := by
  by_cases first : k.val=(firstPhysicalHeight (phase k)).val
  · simp only [physicalPairAffineLower,physicalPairLower,ite_eq_left first,
      ite_eq_left (Fin.ext first),initialPrice_eq,Nat.cast_sum,le_refl]
  have notFirst : k≠firstPhysicalHeight (phase k) := fun h => first (congrArg Fin.val h)
  by_cases last : k.val=(lastPhysicalHeight (phase k)).val
  · simp only [physicalPairAffineLower,physicalPairLower,ite_eq_right first,
      ite_eq_right notFirst,ite_eq_left last,ite_eq_left (Fin.ext last),terminalPrice_eq,Nat.cast_sum,le_refl]
  have notLast : k≠lastPhysicalHeight (phase k) := fun h => last (congrArg Fin.val h)
  simp only [physicalPairAffineLower,physicalPairLower,ite_eq_right first,ite_eq_right notFirst,
    ite_eq_right last,ite_eq_right notLast,growingPhysicalRefund,initialPrice_eq,boxCount_eq]
  exact lower_of_slope (physicalBoxes (phase k)) (firstBoxPrice (phase k)) _ _ _ _ _ (slope_le (phase k))

#print axioms physicalPairAffineLower_le

end OppermannP2.{stem}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('band', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--refund-bridge', type=Path,
                        help='Also write the shared physical refund inequalities to this path.')
    parser.add_argument('--panel-source', type=Path,
                        help='Read the physical panel anchors from the same later band used by the ledger generator.')
    parser.add_argument('--refund-affine', type=Path,
                        help='Also write the one-slope-per-parity lower refund certificate to this path.')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.panel_source is not None and args.refund_bridge is None:
        parser.error('--panel-source requires --refund-bridge')
    stem, rendered = lean_receipts(args.band)
    output = args.output or PROJECT / 'OppermannP2' / 'Analytic' / stem / 'PaidReceipts.lean'
    sources = [(output, rendered)]
    if args.refund_bridge:
        sources.append((args.refund_bridge, lean_refund_bridge(args.band, args.panel_source)))
    if args.refund_affine:
        sources.append((args.refund_affine, lean_affine_refund(args.band)))
    for path, content in sources:
        if args.check:
            if not path.is_file() or path.read_text() != content:
                parser.error(f'Generated receipt source differs from {path}')
        elif not path.exists() or path.read_text() != content:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        print(path)


if __name__ == '__main__':
    main()
