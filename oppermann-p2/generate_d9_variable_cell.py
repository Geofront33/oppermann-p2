"""Generate chunked Lean statements for a numerical variable-cutoff D9 proposal."""

import argparse
import json
from pathlib import Path

from check_d9_lower_sliced import endpoint, read_tsv


MODULES = "OppermannP2.Analytic.VariableD9Cells"
NAMESPACE = "OppermannP2.AdaptiveD9VariableCells"


def template(name):
    return f"""namespace {name}

open Finset
open AdaptiveD9VariableReadouts
open AdaptivePairRepriced (Choice)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

"""


def write(output, leaf, imports, text):
    header = ''.join(f'import {module}\n' for module in imports)
    path = output/f'{leaf}.lean'
    content = f'{header}\n{text}'
    if not path.is_file() or path.read_text() != content:
        path.write_text(content)


def finite_cases(prefix, size, steps, target, lemma):
    text = ''
    for begin in range(0, size, steps):
        count = min(steps, size-begin)
        text += (
            f'theorem {lemma}{begin} : ∀ t : Fin {count}, {target} ({prefix+begin}+t.val) := by\n'
            '  decide +kernel\n\n'
        )
    return text


def finite_join(prefix, size, steps, target, lemma, final):
    text = f'theorem {final} (i : ℕ) (start : {prefix} ≤ i) (stop : i < {prefix+size}) : {target} i := by\n'
    for begin in range(0, size, steps):
        count = min(steps, size-begin)
        if begin+count == size:
            text += f'  exact at_index {lemma}{begin} (by omega) (by omega)\n\n'
        else:
            text += (
                f'  by_cases b{begin} : i < {prefix+begin+count}\n'
                f'  · exact at_index {lemma}{begin} (by omega) (by omega)\n'
            )
    return text


def generate(proposal, output, source_path, mark_stride, pair_stride):
    meta = json.loads((proposal/'summary.json').read_text())
    a, z, y, j, k = (meta[key] for key in ('a','Z','Y','J','k'))
    first, last = z//4, (y-1)//4
    marker_path = json.dumps(f'{source_path}/markers.tsv',ensure_ascii=False)
    pair_path = json.dumps(f'{source_path}/pairs.tsv',ensure_ascii=False)
    cell = f'Cell{a}'
    ns = f'{NAMESPACE}.{cell}'
    mark = [tuple(row[key] for key in ('i','bill','analytic')) for row in read_tsv(proposal/'marked-costs.tsv')]
    pair = [tuple(row[key] for key in ('p','q','bill','physical','analytic'))
            for row in read_tsv(proposal/'pair-costs.tsv')]
    choice = [row.split('\t') for row in (proposal/'pairs.tsv').read_text().splitlines()[1:]]
    if [i for i,_,_ in mark] != list(range(first,last+1)):
        raise ValueError('incorrect marker indices')
    if sorted({(p,q) for p,q,*_ in pair}) != [(p,q) for p,q,*_ in pair]:
        raise ValueError('incorrect pair box keys')
    if [(int(c[0]),int(c[1])) for c in choice] != [(p,q) for p,q,_,direct,analytic in pair if direct<analytic]:
        raise ValueError('chosen boxes mismatch')
    marked, refund = sum(word for _,word,_ in mark),sum(word for _,_,word,_,_ in pair)
    if (marked,refund) != (meta['marked'],meta['refund']):
        raise ValueError('ledger totals mismatch')
    if endpoint(a) != meta['lower'] or endpoint(j)-1 != meta['upper']:
        raise ValueError('integer endpoints mismatch')
    if not meta['margin'] > 0:
        raise ValueError('a positive margin is required for this certificate')

    output.mkdir(parents=True,exist_ok=True)
    setup = cell+'Data'
    data = template(ns)
    data += f'''noncomputable section

def markerData : Array (Option WeightedFirstMarkedData.Column) :=
  d9VariableMarkerData% {first}, {last}, {marker_path}

def columns := markerRow {z} markerData

def pairData : Array Choice :=
  d9VariablePairData% {pair_path}

def choices : List Choice := pairData.toList

def markerWords : Array ℕ := #[{','.join(str(word) for _,word,_ in mark)}]

def markBudget (i : ℕ) : ℕ := markerWords[i-{first}]?.getD 0

def pairWords : List ((ℕ×ℕ)×(ℕ×Bool)) := [
'''
    data += ',\n'.join(f'  (({p},{q}),({word},{str(direct<analytic).lower()}))' for p,q,word,direct,analytic in pair)
    data += f''']

def boxKeys : List (ℕ×ℕ) := pairWords.map Prod.fst

def boxes : Finset (ℕ×ℕ) := boxKeys.toFinset

def pairBudget (b : ℕ×ℕ) : ℕ := (boxDatum pairWords b).1

end

end {ns}
'''
    write(output,setup,['OppermannP2.Analytic.AdaptiveD9VariableData',
          'OppermannP2.Analytic.AdaptiveD9VariableReadouts'],data)

    marker_leaf = cell+'Markers'
    block = template(ns)
    block += f'''noncomputable abbrev markBank := VariableD9MarkerBanks.banks

def MarkCondition (i : ℕ) : Prop :=
  ColumnChecked markBank {a} {z} i (columns i) ∧
    AdaptiveD9VariableLedger.analyticWord markBank {k} {z} {y} columns i ≤ markBudget i

noncomputable instance (i : ℕ) : Decidable (MarkCondition i) := by
  unfold MarkCondition
  infer_instance

'''
    block += finite_cases(first,len(mark),mark_stride,'MarkCondition','markAt')
    block += finite_join(first,len(mark),mark_stride,'MarkCondition','markAt','allMarks')
    block += f'''theorem marker_total : (∑ i ∈ Icc {first} {last}, markBudget i) = {marked} := by
  decide +kernel

end {ns}
'''
    write(output,marker_leaf,[f'{MODULES}.{setup}','OppermannP2.Analytic.VariableD9MarkerBanks.All'],block)

    pair_leaves = []
    pair_conditions = [('choice',len(choice),f'WideD9PairBanks.Checked WideD9PairBanks.banks {a} {z} {j} {y} choices[i]'),
                       ('credit',len(pair),f'CreditChecked {k} {z} {j} {y} choices pairWords boxKeys[i]')]
    for kind, count, condition in pair_conditions:
        label = kind.capitalize()
        for begin in range(0,count,pair_stride):
            leaf = f'{cell}{label}{begin}'
            length = min(pair_stride,count-begin)
            text = template(ns)
            text += f'''theorem {kind}{begin} : ∀ t : Fin {length},
    ({condition.replace('[i]',f'[{begin}+t.val]!')}) := by
  decide +kernel

end {ns}
'''
            imports = [f'{MODULES}.{setup}']
            if kind == 'choice':
                imports.append('OppermannP2.Analytic.WideD9PairBanks.All')
            write(output,leaf,imports,text)
            pair_leaves.append(leaf)

    final = template(ns)
    final += f'''open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)

theorem gross : AdaptiveD9VariableLedger.grossWordAt {k} {z} {j} {y} = {meta['gross']} := by
  decide +kernel

private theorem boxKeys_nodup : boxKeys.Nodup := by
  have increasing : (boxKeys.map (fun b => 65536*b.1+b.2)).IsChain (· < ·) := by
    decide +kernel
  exact List.Nodup.of_map _ (List.sortedLT_iff_isChain.mpr increasing).nodup

theorem pair_total : (∑ b ∈ boxes, pairBudget b) = {refund} := by
  exact (sum_boxDatum pairWords boxKeys_nodup).trans (by decide +kernel)

'''
    for kind, count, condition in pair_conditions:
        predicate = f'{kind[0].upper()+kind[1:]}Condition'
        final += f'private def {predicate} (i : ℕ) : Prop := {condition.replace("[i]","[i]!")}\n\n'
        final += finite_join(0,count,pair_stride,predicate,kind,f'all{predicate}')
    final += f'''theorem margin_eq :
    (({meta['gross']}:ℤ) - {marked} - SievePointwise.dyadicSquareDebit {a} {z} HalfTable.scale + {refund}) =
      {meta['margin']} := by decide +kernel

theorem verified (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^{a} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{j}) : HoldsAt n := by
  refine AdaptiveD9VariableReadouts.holdsAt_with_upper theta root strong markBank WideD9PairBanks.banks
    (k:={k}) (Z:={z}) (J:={j}) (Y:={y})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) lo hi.le columns ?_ boxes choices ?_
    {meta['gross']} {marked} {refund} gross ?_ ?_ (by decide +kernel)
  · intro i hi col selected
    obtain ⟨lb,ub⟩ := mem_Icc.mp hi
    exact columnChecked_sound markBank (allMarks i lb (by omega)).1 col selected
  · intro c hc
    obtain ⟨i,fit,rfl⟩ := List.mem_iff_getElem.mp hc
    have small : i < {len(choice)} := (show choices.length = {len(choice)} from rfl) ▸ fit
    simpa only [ChoiceCondition,getElem!_pos choices i fit] using allChoiceCondition i (Nat.zero_le _) small
  · have h := marked_budget markBank {k} {z} {y} columns markBudget (fun i hi => by
      obtain ⟨lb,ub⟩ := mem_Icc.mp hi
      exact (allMarks i lb (by omega)).2)
    exact h.trans marker_total.le
  · refine pair_total.ge.trans (pair_budget {k} {z} {j} {y} boxes choices pairBudget ?_)
    intro b hb
    rw [boxes,List.mem_toFinset] at hb
    obtain ⟨i,fit,rfl⟩ := List.mem_iff_getElem.mp hb
    have small : i < {len(pair)} := (show boxKeys.length = {len(pair)} from rfl) ▸ fit
    have checked := Eq.mp
      (congrArg (CreditChecked {k} {z} {j} {y} choices pairWords) (getElem!_pos boxKeys i fit))
      (allCreditCondition i (Nat.zero_le _) small)
    exact creditChecked_sound {k} {z} {j} {y} choices pairWords _ checked

def lower : ℕ := {meta['lower']}
def upper : ℕ := {meta['upper']}

open AdaptiveD9HeightBand (height)

private theorem endpoints :
    height (lower-1) < 2^{a} ∧ 2^{a} ≤ height lower ∧
    height upper < 2^{j} ∧ 2^{j} ≤ height (upper+1) := by decide +kernel

theorem height_iff (n : ℕ) :
    (2^{a} ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^{j}) ↔ lower ≤ n ∧ n ≤ upper :=
  AdaptiveD9HeightBand.height_iff endpoints n

#print axioms verified

end {ns}
'''
    write(output,cell,[f'{MODULES}.{marker_leaf}',*(f'{MODULES}.{name}' for name in pair_leaves),
          'OppermannP2.Analytic.AdaptiveD9HeightBand','OppermannP2.Analytic.AdaptiveD9VariableWordSum'],final)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proposal',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--source-path',required=True,help='Workspace-relative path to the proposal TSVs')
    parser.add_argument('--mark-stride',type=int,default=8)
    parser.add_argument('--pair-stride',type=int,default=48)
    args = parser.parse_args()
    if min(args.mark_stride,args.pair_stride) < 1:
        parser.error('strides must be positive')
    generate(args.proposal,args.output,args.source_path,args.mark_stride,args.pair_stride)
