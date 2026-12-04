#!/usr/bin/env python3
"""Generate an indexed compact D9 price reader and replace selected readout leaves."""

import argparse
from csv import DictReader
import json
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('band',type=Path)
parser.add_argument('--from-index',type=int)
parser.add_argument('--piece-size',type=int,default=2)
parser.add_argument('--use-in-groups',action='store_true',
                    help='Use the indexed leaves directly in later, untouched proof groups.')
args=parser.parse_args()
if args.piece_size<1 or args.from_index is not None and args.from_index<0:
    parser.error('use a positive piece size and a nonnegative first index')
data=args.band
s=json.loads((data/'summary.json').read_text())
anchor, stop, cutoff=(s[k] for k in ('anchor','upper','cutoff'))
span=stop-anchor
short=f'AdaptiveD9CompactBand{anchor}Through{stop}'
namespace=f'OppermannP2.{short}'
module=f'OppermannP2.Analytic.{short}'
directory=Path(*module.split('.'))
with (data/'pairs.tsv').open() as file:
    rows=list(DictReader(file,delimiter='\t'))
positions={(int(row['p']),int(row['q'])): i for i,row in enumerate(rows)}
count=len(rows)
slots=','.join(str(positions.get(tuple(key),count)) for key in s['pair_boxes'])
reader=f'''import OppermannP2.Analytic.AdaptiveD9IndexedPrice
import {module}.ReadoutDecisions

namespace {namespace}

open AdaptiveD9CompactPairBanks (bandPrice choiceKey indexedPrice bandPrice_eq_indexedPrice)
open AdaptiveD9CompactPhysical (boxWord)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem choice_size : choiceData.size={count} := by decide +kernel

private theorem choices_list : choices=choiceData.toList := by
  apply List.ext_getElem
  · simp [choices,choice_size]
  · intro i hleft hright
    have bound : i<choiceData.size := by simpa using hright
    simp only [choices,List.getElem_map,List.getElem_finRange,Array.getElem_toList]
    exact getElem!_pos choiceData i bound

private theorem choices_unique : (choices.map choiceKey).Nodup := by
  rw [choices_list]
  have chain : (choiceData.toList.map (fun b => 65536*b.p+b.q)).IsChain (· < ·) := by decide +kernel
  apply List.Nodup.of_map (fun b => 65536*b.1+b.2)
  rw [List.map_map]
  exact (List.sortedLT_iff_isChain.mpr chain).nodup

private theorem choice_at_mem {{slot : ℕ}} (inside : slot<{count}) : choiceData[slot]! ∈ choices := by
  unfold choices
  exact List.mem_map.mpr ⟨⟨slot,inside⟩,by simp,rfl⟩

def pairSlots : Array ℕ := #[{slots}]

def IndexedPairCondition (k : Fin {span}) (idx : ℕ) : Prop :=
  let b := boxKeys[idx]!
  let bill := pairPay k idx
  if bill.1=0 then True
  else if bill.2 then
    let slot := pairSlots[idx]!
    slot < {count} ∧ (choiceKey choiceData[slot]! == b) = true ∧
      bill.1 ≤ indexedPrice {cutoff} (localHeight k) (localHeight k+1) (trim k) choiceData[slot]!
  else bill.1 ≤ boxWord (tables k) (K k) {cutoff} (localHeight k+1) (trim k) b

instance (k : Fin {span}) (idx : ℕ) : Decidable (IndexedPairCondition k idx) := by
  unfold IndexedPairCondition
  infer_instance

attribute [local irreducible] pairSlots choiceData tables boxKeys choices pairPay

theorem indexedPair_checked (k : Fin {span}) (idx : ℕ) (checked : IndexedPairCondition k idx) :
    PairWordCondition k idx := by
  unfold IndexedPairCondition at checked
  unfold PairWordCondition
  dsimp only at checked ⊢
  by_cases noCredit : (pairPay k idx).1=0
  · simp only [ite_eq_left noCredit]
  · by_cases analytic : (pairPay k idx).2=true
    · simp only [ite_eq_right noCredit,ite_eq_left analytic] at checked ⊢
      obtain ⟨inside,key,paid⟩ := checked
      have located := beq_iff_eq.mp key
      rw [←located,bandPrice_eq_indexedPrice _ _ _ _ choices_unique (choice_at_mem inside)]
      exact paid
    · simpa only [ite_eq_right noCredit,ite_eq_right analytic] using checked

#print axioms indexedPair_checked

end
end {namespace}
'''
reader_path=directory/'IndexedPairReadouts.lean'
if not reader_path.exists() or reader_path.read_text()!=reader:
    reader_path.write_text(reader)

if args.from_index is not None:
    from subdivide_d9_readout import CHECK, IMPORT
    for leaf in sorted(directory.glob('PairReadout*.lean')):
        match=re.fullmatch(r'PairReadout(\d+)',leaf.stem)
        if match is None or int(match[1])<args.from_index:
            continue
        text=leaf.read_text()
        found=CHECK.search(text)
        if found is None:
            if f'import {module}.IndexedPairReadouts\n' in text:
                continue
            raise ValueError(f'restore the original readout before switching {leaf} to an index')
        name,size,condition,first=found.groups()
        size,first=int(size),int(first)
        splits=[(offset,min(args.piece_size,size-offset)) for offset in range(0,size,args.piece_size)]
        checks=[]
        for offset,length in splits:
            checks.append(f'''private theorem {name}_part{offset} : ∀ i : Fin {length}, {condition} ({first+offset}+i.val) := by
  have checked : ∀ (i : Fin {length}) (k : Fin {span}), IndexedPairCondition k ({first+offset}+i.val) := by
    decide +kernel
  exact fun i k => indexedPair_checked k _ (checked i k)''')
        lengths='['+', '.join(str(length) for _,length in splits)+']'
        evidence=''.join(f'.cons {name}_part{offset} (' for offset,_ in splits)
        evidence+=f'.nil {first+size}'+')'*len(splits)
        checks.append(f'''theorem {name} : ∀ i : Fin {size}, {condition} ({first}+i.val) := by
  have ranges : OppermannP2.FiniteIntervalReceipts.Ranges {condition} {first} {lengths} :=
    {evidence}
  intro i
  exact ranges.atIndex (Nat.le_add_right _ _) (by simpa using Nat.add_lt_add_left i.isLt {first})''')
        result=CHECK.sub(lambda _: '\n\n'.join(checks),text,count=1)
        leaf.write_text(IMPORT+f'import {module}.IndexedPairReadouts\n'+result)

    if args.use_in_groups:
        for group in sorted(directory.glob('ReplayGroupPairReadout*.lean')):
            saved=group.read_text()
            starts=[int(i) for i in re.findall(r'^theorem pairreadout_(\d+)\b',saved,re.M)]
            if not starts or min(starts)<args.from_index or 'IndexedPairReadouts' in saved:
                continue
            headers,footers,bodies=set(),set(),[]
            for start in starts:
                leaf=(directory/f'PairReadout{start}.lean').read_text()
                head,separator,rest=leaf.partition('\nprivate theorem ')
                body,closer,foot=rest.partition('\nend\n')
                if not separator or not closer or 'IndexedPairReadouts' not in head:
                    raise ValueError(f'expected an indexed receipt at {start}')
                headers.add(head)
                footers.add(foot)
                bodies.append('private theorem '+body.strip())
            if len(headers)!=1 or len(footers)!=1:
                raise ValueError(f'different proof scopes in {group}')
            group.write_text(headers.pop()+'\n'+'\n\n'.join(bodies)+'\n\nend\n'+footers.pop())
