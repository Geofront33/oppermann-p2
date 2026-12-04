#!/usr/bin/env python3
"""Generate the shared Lean proof shell for a forward compact D9 band."""

import argparse
import csv
import json
from pathlib import Path
import re


ANALYTIC = Path(__file__).resolve().parents[1] / 'OppermannP2' / 'Analytic'
TEMPLATE = 'AdaptiveD9CompactBand2096Through2110'


def replace_numbers(text, changes):
    return re.sub(r'\b\d+\b', lambda match: str(changes.get(int(match[0]), match[0])), text)


class Band:
    def __init__(self, archive, panel_source, geometry_group=1, marker_geometry_width=12,
                 split_marker_geometry=(), module_name=None):
        self.summary = json.loads((archive / 'summary.json').read_text())
        signed = json.loads((archive / 'signed-chord.json').read_text())
        self.start = signed['anchor']
        self.stop = signed['upper']
        self.cutoff = signed['cutoff']
        self.trim = signed['trim']
        self.span = self.stop - self.start
        self.marker_columns = signed['marker_columns']
        self.marker_rectangles = signed['marker_rectangles']
        self.pair_profiles = signed['pair_profiles']
        self.first_marker = self.cutoff // 4
        self.last_marker = self.first_marker + self.marker_columns - 1
        self.band = module_name if module_name is not None else f'AdaptiveD9CompactBand{self.start}Through{self.stop}'
        self.output = ANALYTIC / self.band
        self.geometry_group = geometry_group
        self.marker_geometry_width = marker_geometry_width
        self.split_marker_geometry = set(split_marker_geometry)
        borrowed = json.loads((panel_source / 'summary.json').read_text())
        self.panels = {a % 2: a for a in borrowed['panel_heights']}
        self.panes = [self.panels[(self.start + phase) % 2] for phase in range(2)]
        self.initial = self.summary['rows'][:2]
        self.terminal = [self.summary['rows'][phase + 2 * ((self.span - 1 - phase) // 2)] for phase in range(2)]
        self.rough_step = signed['rough_growth_per_trim']
        self.budget = signed['slack']
        self.floor = signed['min_after'] + self.budget
        self.endpoint_costs = [signed['endpoint_costs'][str(row['a'])]['cost']
                               for phase in range(2) for row in (self.initial[phase], self.terminal[phase])]
        with (archive / 'pairs.tsv').open() as file:
            pairs = [(int(row['p']), int(row['q'])) for row in csv.DictReader(file, delimiter='\t')]
        if len(pairs) != self.pair_profiles:
            raise ValueError('The pair geometry and signed chord have different profile counts')
        self.pair_sum_lo = min(p + q for p, q in pairs)
        self.pair_sum_hi = max(p + q for p, q in pairs)
        self.gap_lo = self.start + 1 - self.trim - 4 * (self.pair_sum_hi + 2)
        self.gap_hi = max(row['J'] - row['Y'] for row in self.terminal) - 4 * (self.pair_sum_lo + 2)
        self.direct_anchor = max(410, -min(signed['direct_exponents'], default=0))
        self.direct_band = self.direct_anchor + max(15, self.span-1)
        self.mark_norm = max(131, (309*self.cutoff+499)//500)
        self.pair_norm = max(131, (62*self.cutoff+99)//100)
        self.pair_error = 105 * self.pair_norm + 1
        pair_gap_cost = (self.pair_error*(2*self.gap_hi+15)+2*self.trim-1)//(2*self.trim)
        self.pair_allowance = max(10000, 31+pair_gap_cost)
        self.mark_allowance = 19 * self.mark_norm * self.marker_rectangles + 4356 * self.marker_columns
        if self.budget < self.mark_allowance + self.pair_allowance * len(pairs):
            raise ValueError('The common rounding bounds exceed the band budget')
        if 2 * self.trim * (self.pair_allowance - 31) < self.pair_error * (2 * self.gap_hi + 15):
            raise ValueError('The pair rounding bound exceeds the per-box budget')
        self.changes = {14: self.span, 2096: self.start, 2097: self.start + 1, 2110: self.stop,
                        204: self.cutoff, 51: self.first_marker, 234: self.last_marker,
                        235: self.last_marker + 1, 1025: self.trim,
                        936: 4 * self.last_marker, 667: self.pair_profiles, 184: self.marker_columns,
                        10550: self.marker_rectangles, 258: (max(row['Y'] for row in self.terminal) - 1) // 4 + 1}

    def template(self, name):
        source = (ANALYTIC / TEMPLATE / f'{name}.lean').read_text()
        source = (source.replace(TEMPLATE, self.band).replace('MarkersAt204', f'MarkersAt{self.cutoff}')
                  .replace('SignedError.row204', f'SignedError.row{self.cutoff}'))
        if self.cutoff > 215:
            source = source.replace('AdaptiveD9CompactMarkerBank.AtCutoff', 'AdaptiveD9CompactMarkerBank.Extended')
            source = source.replace(f'AdaptiveD9CompactRows.MarkersAt{self.cutoff}.SignedError.row{self.cutoff}',
                                    'markerBank.errorRow')
            source = source.replace('column_lower_wide packedPower packedPower_envelope markerBank',
                'column_lower_wide_with_relative packedPower packedPower_envelope 204 (relativeWord markerBank col.level)')
            source = source.replace('column_upper packedPower packedPower_envelope markerBank',
                'column_upper_with_relative packedPower packedPower_envelope 204 (relativeWord markerBank col.level)')
            source = source.replace('(i:=i) markerBank (col:=col) shape (power:=power)',
                '(i:=i) (col:=col) (fun r => (shape.2.2.2 r).2) (power:=power)')
            source = source.replace('    spatialSum_le_anchor (', '    spatialSum_le_anchor_of_cells (')
            if name == 'MarkedChord':
                source = source.replace('simp only [markedForOn]',
                    'simp only [markedForOn, AdaptiveD9CompactMarkerBank.Extended.bandMarkWordWith]')
        return source

    def save(self, name, text):
        path = self.output / f'{name}.lean'
        if not path.is_file() or path.read_text() != text:
            path.write_text(text)

    def port(self, name, changes=None):
        self.save(name, replace_numbers(self.template(name), self.changes | (changes or {})))

    def geometry(self, key, starts, stop):
        prefix = key[0].lower() + key[1:]
        blocks = list(zip(starts, starts[1:] + [stop], strict=True))
        modules = []
        for index in range(0, len(blocks), self.geometry_group):
            group = blocks[index:index+self.geometry_group]
            name = f'{key}{group[0][0]}'
            modules.append(name)
            checks = '\n\n'.join(
                f'theorem {prefix}{start} : {key}Block {start} {end-start} := by decide +kernel\n\n'
                f'#print axioms {prefix}{start}' for start, end in group)
            self.save(name, f'''import OppermannP2.Analytic.{self.band}.{key}Base

namespace OppermannP2.{self.band}

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

{checks}

end OppermannP2.{self.band}
''')
        if self.geometry_group > 1:
            for path in self.output.glob(f'{key}[0-9]*.lean'):
                if path.stem[len(key):].isdigit() and path.stem not in modules:
                    if path.read_text().startswith(f'import OppermannP2.Analytic.{self.band}.{key}Base\n'):
                        path.unlink()
        if key == 'MarkerGeometry':
            module, lhs = 'AnalyticGeometry', 'i'
            law, rest = 'markerGeometry_of_block', '\n\nprivate theorem storedCell_geometry'
            suffix, changes = '(by decide) (by omega) (by omega) hi', {343: self.direct_band}
        else:
            module, lhs = 'PairGeometry', 'i.val'
            law, rest = 'routeGeometry_of_block', '\n\ntheorem route_geometry_gaps'
            suffix = '(by omega) (by omega)'
            changes = {108: self.pair_sum_lo, 171: self.pair_sum_hi, 127: self.pair_norm, 13336: self.pair_error}
        text = replace_numbers(self.template(module), self.changes | changes)
        text = '\n'.join(f'import OppermannP2.Analytic.{self.band}.{name}' for name in modules) + '\n' + '\n'.join(
            line for line in text.split('\n') if not re.search(fr'import .*{key}[0-9]+$', line))
        front = text.index('  by_cases next')
        back = text.index(rest, front)
        cases = ''.join(f'  by_cases next{start} : {lhs} < {end}\n  · exact {law} {prefix}{start} {suffix}\n'
                        for start, end in zip(starts[:-1], starts[1:], strict=True))
        cases += f'  exact {law} {prefix}{starts[-1]} {suffix}'
        self.save(module, text[:front] + cases + text[back:])

    def gross(self):
        phase_digits = [(self.panes[phase]-row['a'])//2 for phase, row in enumerate(self.initial)]
        steps = [self.terminal[phase]['Y']-self.trim for phase in range(2)]
        stage = self.cutoff - 193
        rough = [row['rough'] for row in self.initial]
        source = self.template('GrossSteps')
        source = source.replace('Shared2110', 'EVENPANE').replace('Shared2109', 'ODDPANE')
        source = source.replace('(7-j)', '(PHASE_ZERO-j)').replace('(6-j)', '(PHASE_ONE-j)')
        source = source.replace('=7-j', '=PHASE_ZERO-j').replace('=6-j', '=PHASE_ONE-j')
        source = source.replace('row11', f'row{stage}')
        source = source.replace('def grossPhaseSteps (_ : Fin 2) : ℕ := 6',
                                'def grossPhaseSteps (p : Fin 2) : ℕ := if p.val=0 then STEP_ZERO else STEP_ONE')
        source = source.replace('  unfold grossPhaseSteps at room\n', '')
        split = source.index('  · have parity :')
        done = source.index('\ntheorem gross_from_panel_growth', split)
        header = source[:split]
        branches = source[split:done]
        branches = branches.replace('    have shift :', '    simp only [grossPhaseSteps, BRANCH_TEST] at room\n    have shift :')
        one, two = branches.split('  · have parity :', 2)[1:]
        one = one.replace('BRANCH_TEST', 'ite_eq_left even').replace('EVENPANE','PHASE_A_PANE')
        two = two.replace('BRANCH_TEST', 'ite_eq_right even').replace('ODDPANE','PHASE_B_PANE')
        if self.start % 2:
            one = one.replace('%2=0', '%2≠0').replace('ite_eq_left parity','ite_eq_right parity')
            two = two.replace('%2≠0', '%2=0').replace('ite_eq_right parity','ite_eq_left parity')
            header = header.replace('p.val=0 then scale-read EVENPANE','p.val=0 then scale-read ODDPANE').replace(
                'else scale-read ODDPANE','else scale-read EVENPANE')
        source = header + '  · have parity :' + one + '  · have parity :' + two + source[done:]
        source = source.replace('PHASE_A_PANE', f'Shared{self.panes[0]}').replace('PHASE_B_PANE', f'Shared{self.panes[1]}')
        source = source.replace('EVENPANE', f'Shared{self.panels[0]}').replace('ODDPANE', f'Shared{self.panels[1]}')
        gross_numbers = {8787917322953: rough[0], 8787972052889: rough[1],
                         102303479: self.rough_step[0], 101648026: self.rough_step[1]}
        source = replace_numbers(source, self.changes | gross_numbers)
        source = source.replace('PHASE_ZERO', str(phase_digits[0])).replace('PHASE_ONE', str(phase_digits[1]))
        self.save('GrossSteps', source.replace('STEP_ZERO', str(steps[0])).replace('STEP_ONE', str(steps[1])))
        source = self.template('PhysicalGross').replace(f'import OppermannP2.Analytic.{self.band}.Gross\n',
            f'import OppermannP2.Analytic.{self.band}.Prices\n')
        source = source.replace('Shared2110', f'Shared{self.panels[0]}').replace(
            'Shared2109', f'Shared{self.panels[1]}')
        source = source.replace('have live : j ≤ grossPhaseSteps phase := by dsimp [grossPhaseSteps,j,phase]; omega',
                                'have live : j ≤ grossPhaseSteps phase := by\n    dsimp [grossPhaseSteps,j,phase]\n    split <;> omega')
        source = replace_numbers(source,self.changes | gross_numbers | {12:self.span-2})
        source = source.replace('grossReceipts','endpointGrossReceipts').replace(
            '  · rw [gross_eq k]', '  · rename_i edge\n    rw [gross_at_endpoint k edge]')
        gross_words = ','.join(str(row['gross']) for row in self.summary['rows'][:-1])
        observations = f'''def endpointGrossReceipts : Array ℕ := #[{gross_words}]

private theorem gross_at_endpoint (k : Fin {self.span}) (edge : k.val<2 ∨ {self.span-2}≤k.val) :
    (scale-tables k {self.cutoff} false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale=endpointGrossReceipts[k.val]! := by
  fin_cases k
'''
        for k in range(self.span):
            observations += '  · decide +kernel\n' if k < 2 or k >= self.span - 2 else '  · norm_num at edge\n'
        at = source.index('attribute [local irreducible]')
        self.save('PhysicalGross', source[:at] + observations + '\n' + source[at:])

    def mark_tail(self):
        old = self.template('PhysicalTail')
        header = old[:old.index('def physicalMarkEnvelope')]
        values = re.findall(r'=(\d+) := by decide| ≤ (\d+)\*k.val', (self.output/'PhysicalMarkArithmetic.lean').read_text())
        first_mark = self.last_marker + 1
        ledgers = {}
        body = f'def physicalMarkEnvelope (k : Fin {self.span}) : ℝ :=\n'
        for parity in range(2):
            phase = (parity - self.start) % 2
            initial, terminal = self.initial[phase], self.terminal[phase]
            lo, hi, slope = (int(next(filter(None, entry))) for entry in values[3*phase:3*phase+3])
            ledgers[parity] = (initial['a'],terminal['a'],terminal['Y'],lo,hi,slope)
            body += f'''  {'if localHeight k%2=0 then' if parity==0 else 'else'}
    let r := (((trim k):ℝ)-{self.trim})/{terminal['Y']-self.trim}
    (1-r)*{lo}+r*{hi}+{slope}*(trim k-{self.trim}:ℕ)
'''
        body += f'''
private theorem markEnvelope_sound (k : Fin {self.span}) :
    (trim k:ℝ)*(∑ i∈Icc {first_mark} ((trim k-1)/4), FineD9.markedBitWords (tables k {self.cutoff}) 0 {self.cutoff} (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : {self.trim} ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
'''
        for parity, (anchor,last,end,_,_,slope) in ledgers.items():
            panel = self.panels[parity]
            shift = 2 * (panel-last)
            branch = 'left' if parity == 0 else 'right'
            body += f'''  · have hi : trim k ≤ {end} := by unfold localHeight trim at *; omega
    let t : Fin {end-self.trim+1} := ⟨trim k-{self.trim},by omega⟩
    have geometry : Shared{panel}.Readout.shift (localHeight k)+4*trim k={shift}+4*{end} := by
      unfold Shared{panel}.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared{panel}.Through252.row{self.cutoff-193}
      (tape:=markTape{anchor}) (base:={self.trim}) (stop:={end}) (firstMark:={first_mark}) (Z:={self.cutoff}) (lastShift:={shift})
      markTape{anchor}_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*{first_mark}={4*first_mark} by decide,commonMark{anchor}_lo,commonMark{anchor}_hi,Nat.cast_ofNat,
      show ({end}:ℝ)-{self.trim}={end-self.trim} by norm_num] at fromTape
    have extra : (extraMarkWord markTape{anchor} {self.trim} {end} {4*first_mark} (trim k-{self.trim}):ℝ) ≤ {slope}*(trim k-{self.trim}:ℕ) := by
      exact_mod_cast extraMark{anchor} t
    rw [physicalMarkEnvelope,ite_eq_{branch} even,tables,ite_eq_{branch} even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
'''
        self.save('PhysicalTail', header + body + '\n' + replace_numbers(old[old.index('def physicalMarkUpper'):], self.changes))

    def endpoint(self):
        source = self.template('Endpoint').replace('.RefundNumerics','.AffineRefund')
        source = source.replace('grossReceipts','endpointGrossReceipts')
        opening = 'open AdaptiveD9BandAxes (phase)'
        source = source.replace(opening, opening+f'\nopen private affineRefundReceipt from OppermannP2.Analytic.{self.band}.AffineRefund')
        source = source.replace('physicalPair_floor_le k','physicalPairAffineLower_le k').replace(
            'physicalPairFloor k','physicalPairAffineLower k').replace('physicalPairFloor,','physicalPairAffineLower,affineRefundReceipt,')
        self.save('Endpoint',replace_numbers(source,self.changes | {1591565886:self.floor,1591565885:self.floor-1}))

    def generate(self, residue_powers=False):
        for name in ('PairIndex','AnalyticRectangleCount','MarkedChord','EndpointComputations'):
            self.port(name)
        if residue_powers:
            self.save('FastPowers', f'''import OppermannP2.Analytic.{self.band}.PackedPowers
import OppermannP2.Analytic.AdaptiveD9ResiduePower

namespace OppermannP2.{self.band}

open BrunBudget

abbrev fastPackedPower := residuePower32

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  residuePower32_eq_packed AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

#print axioms fastPackedPower_eq

end OppermannP2.{self.band}
''')
        else:
            self.port('FastPowers')
        self.port('MarkerGeometryBase',{330:self.direct_anchor})
        self.port('PairGeometryBase',{108:self.pair_sum_lo,171:self.pair_sum_hi})
        marker_starts = list(range(self.first_marker,self.last_marker+1,self.marker_geometry_width))
        unknown = self.split_marker_geometry.difference(marker_starts)
        if unknown:
            raise ValueError(f'Unknown marker geometry block starts {sorted(unknown)}')
        for start in self.split_marker_geometry:
            end = min(start+self.marker_geometry_width, self.last_marker+1)
            if end-start < 2:
                raise ValueError(f'Marker geometry block {start} has only one column')
            marker_starts.append((start+end)//2)
        marker_starts.sort()
        self.geometry('MarkerGeometry',marker_starts,self.last_marker+1)
        self.geometry('PairGeometry',list(range(0,self.pair_profiles,32)),self.pair_profiles)
        self.port('MarkedRounding',{127:self.mark_norm,2413:19*self.mark_norm,26258654:self.mark_allowance})
        self.port('AnalyticPairs',{1072:self.start+1-self.trim,440:4*(self.pair_sum_lo+2),692:4*(self.pair_sum_hi+2),
                   380:self.gap_lo,639:self.gap_hi,1293:2*self.gap_hi+15,13336:self.pair_error,
                   8500:self.pair_allowance,5669500:self.pair_allowance*self.pair_profiles})
        self.port('CommonChord',{1591565885:self.floor-1})
        old_costs = (8345935000034750,8397951339503385,8338369552197775,8394598846316422)
        self.port('SignedEndpoints',dict(zip(old_costs,self.endpoint_costs,strict=True)) | {60000000:self.budget})
        self.gross()
        self.mark_tail()
        self.endpoint()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('band',type=Path)
    parser.add_argument('--panel-source',type=Path,required=True)
    parser.add_argument('--geometry-group',type=int,default=1,
                        help='Keep this many independent geometry checks in each Lean module.')
    parser.add_argument('--marker-geometry-width',type=int,default=12,
                        help='Maximum number of columns in one marker geometry check.')
    parser.add_argument('--split-marker-geometry',type=int,nargs='+',default=[],
                        help='Split each listed marker geometry block at its midpoint.')
    parser.add_argument('--residue-powers',action='store_true',
                        help='Use the 32 checked power residues in the endpoint replay.')
    args=parser.parse_args()
    if min(args.geometry_group,args.marker_geometry_width) < 1:
        parser.error('geometry group size and marker width must be positive')
    band=Band(args.band,args.panel_source,args.geometry_group,args.marker_geometry_width,args.split_marker_geometry)
    band.generate(args.residue_powers)
    print(band.band, 'margin lower bound', band.floor-band.budget,
          'marker and pair allowances', band.mark_allowance, band.pair_allowance*band.pair_profiles)
