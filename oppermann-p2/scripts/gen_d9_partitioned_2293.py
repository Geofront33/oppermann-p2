#!/usr/bin/env python3
"""Generate the shared physical and signed D8 Lean modules for the two Z239 chords."""

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PROJECT))

from generate_d9_compact_ledger import adjacent_range_check, band_shapes, chunks
from check_d9_compact_cell import analytic_refund_terms
from scripts.check_d9_signed_chord import ROUTE_MIRROR
from scripts.generate_d9_band_paid_receipts import endpoint_proofs, mark_endpoint_proofs, paid_mask_proofs
from scripts.generate_d9_forward_proof import Band, replace_numbers

ANALYTIC = PROJECT/'OppermannP2/Analytic'
ARCHIVE = PROJECT/'data/compact-d9/compression/2293-2354-z239/proof-inputs'
MODEL = 'AdaptiveD9CompactBand2260Through2293'
PANELS = 'AdaptiveD9CompactBand2354Through2360'
PANEL_INPUT = PROJECT/'data/compact-d9/bands/2354-2360'
LOCAL_MODEL = 'AdaptiveD9CompactBand2260Through2276'
ENDPOINT_MODEL = 'AdaptiveD9CompactBand2251Through2260'


class CommonRefund:
    def __init__(self, source):
        self.source = source
        self.record = json.loads((source/'summary.json').read_text())
        self.anchor = self.record['anchor']
        self.stop = self.record['upper']
        self.span = self.stop-self.anchor
        self.cutoff = self.record['cutoff']
        self.trim = self.record['trim']
        self.name = f'AdaptiveD9CompactBand{self.anchor}Through{self.stop}'
        self.namespace = f'OppermannP2.{self.name}'
        self.module = f'OppermannP2.Analytic.{self.name}'
        self.destination = ANALYTIC/self.name
        self.destination.mkdir(exist_ok=True)
        self.routes = self.record['routes']
        self.count = len(self.routes)
        lower = min(p+q for p,q,_ in self.routes)
        upper = max(p+q for p,q,_ in self.routes)
        gap = self.record['pair_max_gap']
        norm = (62*self.cutoff+99)//100
        center = self.anchor+1-self.trim
        self.changes = {2260:self.anchor,2293:self.stop,33:self.span,233:self.cutoff,1104:self.trim,
                        441:self.count,4410000:self.count*10000,127:lower,181:upper,
                        516:4*(lower+2),732:4*(upper+2),1157:center,425:center-4*(upper+2),
                        657:gap,1329:2*gap+15,145:norm,15226:105*norm+1}

    def save(self, name, contents):
        path = self.destination/f'{name}.lean'
        if not path.is_file() or path.read_text()!=contents:
            path.write_text(contents)

    def write_module(self, name, imports, body):
        header = '\n'.join(f'import {module}' for module in imports)
        self.save(name, f'''{header}

namespace {self.namespace}

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

{body.rstrip()}

end {self.namespace}
''')

    def template(self, name):
        text = (ANALYTIC/MODEL/f'{name}.lean').read_text().replace(MODEL,self.name)
        return replace_numbers(text,self.changes)

    def data(self):
        input_file = self.source/'pairs.tsv'
        self.write_module('PairData',['OppermannP2.Analytic.AdaptiveD9VariableData'],f'''
-- Pair data SHA-256 {sha256(input_file.read_bytes()).hexdigest()}
def choiceData : Array AdaptivePairRepriced.Choice :=
  d9VariablePairData% "{input_file.relative_to(PROJECT)}"
''')
        self.save('Data',self.template('Data'))
        groups = self.choice_checks()
        self.write_module('CheckedChoices',['OppermannP2.FiniteIntervalReceipts',
                          *(f'{self.module}.{name}' for name,*_ in groups)],
                          adjacent_range_check('Choice',groups)+'\n#print axioms allChoice')
        words = ',\n  '.join(','.join(f'({p},{q})' for p,q in self.record['pair_boxes'][i:i+10])
                             for i in range(0,len(self.record['pair_boxes']),10))
        prices = re.sub(r'(def boxKeys : List \(ℕ×ℕ\) := \[).*?(\]\n)',
                        lambda match:match[1]+f'\n  {words}'+match[2],self.template('Prices'),flags=re.DOTALL)
        self.save('Prices',prices)
        self.save('CommonChord',self.template('CommonChord'))

    def choice_checks(self):
        if self.anchor==2293:
            return chunks(self.write_module,self.module,'Choice',0,self.count,16)
        base = 'AdaptiveD9CompactBand2293Through2325'
        baseline = ARCHIVE/'2293-2325/common/pairs.tsv'
        with baseline.open() as stream:
            donor_rows = list(csv.DictReader(stream,delimiter='\t'))
        with (self.source/'pairs.tsv').open() as stream:
            requested_rows = list(csv.DictReader(stream,delimiter='\t'))

        def signature(row):
            return tuple(value for key,value in row.items() if key not in {'q','spatial'})

        donor_index = {signature(row):index for index,row in enumerate(donor_rows)}
        checked = []
        for start in range(0,self.count,16):
            name = f'Choice{start}'
            length = min(16,self.count-start)
            body = f'''open AdaptiveD9CompactPairBanks

theorem choice_{start} : ∀ i : Fin {length}, ChoiceCondition ({start}+i.val) := by
  intro i
  fin_cases i
'''
            for index in range(start,start+length):
                donor = donor_index.get(signature(requested_rows[index]))
                if donor is None:
                    body += '  · decide +kernel\n'
                else:
                    body += (f'  · exact ProfileChecked.reuse_profile ({base}.allChoice {donor} '
                             '(by decide) (by decide)) (by decide +kernel) (by decide +kernel)\n')
            self.write_module(name,[f'{self.module}.Data',f'OppermannP2.Analytic.{base}.CheckedChoices',
                              'OppermannP2.Analytic.AdaptiveD9PairProfileReuse'],body)
            checked.append((name,f'choice_{start}',start,length))
        return checked

    def geometry(self):
        route_source = runpy.run_path(str(ROUTE_MIRROR))['lean_source']
        self.save('PairRoutes',route_source([int(word) for _,_,word in self.routes],self.namespace,
                                          self.anchor,'scripts/gen_d9_partitioned_2293.py'))
        for name in ('PairIndex','PairGeometryBase','AnalyticPairs'):
            self.save(name,self.template(name))
        starts = list(range(0,self.count,32))
        ends = starts[1:]+[self.count]
        for start,end in zip(starts,ends,strict=True):
            self.write_module(f'PairGeometry{start}',[f'{self.module}.PairGeometryBase'],
                              f'theorem pairGeometry{start} : PairGeometryBlock {start} {end-start} := by decide +kernel')
        geometry = self.template('PairGeometry')
        _,body = geometry.split('/-!',1)
        prefix,tail = body.split('theorem route_geometry_gaps',1)
        prefix = prefix.split('  by_cases next',1)[0]
        cases = ''.join(f'  by_cases next{start} : i.val < {end}\n'
                        f'  · exact routeGeometry_of_block pairGeometry{start} (by omega) (by omega)\n'
                        for start,end in zip(starts[:-1],ends[:-1],strict=True))
        cases += f'  exact routeGeometry_of_block pairGeometry{starts[-1]} (by omega) (by omega)\n\n'
        imports = '\n'.join(f'import {self.module}.PairGeometry{start}' for start in starts)
        self.save('PairGeometry',imports+'\n\n/-!'+prefix+cases+'theorem route_geometry_gaps'+tail)

    def physical(self):
        receipts = [[(p,q,bill,0) for p,q,bill in lane] for lane in self.record['physical_receipts']]
        source = self.template('PaidReceipts')
        for phase,lane in enumerate(receipts):
            words = ',\n  '.join(f'⟨({p},{q}),{bill}⟩' for p,q,bill,_ in lane)
            source = re.sub(rf'(private def phase{phase}Receipts : List PhysicalReceipt := \[).*?(\]\n)',
                            lambda match:match[1]+f'\n  {words}'+match[2],source,flags=re.DOTALL)
        head = source[:source.index('private def physicalKeys')]
        defs = source[source.index('private def physicalKeys'):source.index('private def PaidKeyMask')]
        mask = paid_mask_proofs(self.count)
        selected = source[source.index('theorem paid_route_not_selected'):source.index('private def firstCondition')]
        checked = endpoint_proofs('first','firstPhysicalHeight','firstPrice',self.span,self.cutoff,receipts)
        self.save('PaidReceipts',head+defs+mask+'\n'+selected+checked+
                  f'\n#print axioms firstBoxPrice_sound\n\nend {self.namespace}\n')
        physical = self.template('PhysicalPair').replace('AdaptiveD9CompactBand2251Through2260',PANELS)
        self.save('PhysicalPair',physical)
        affine = []
        for phase,lane in enumerate(receipts):
            j = self.anchor+phase+1
            slope = sum(Fraction(4*self.trim*bill,4*(j-self.trim)-16*(p+q)-2) for p,q,bill,_ in lane)
            affine.append(f'⟨{sum(bill for _,_,bill,_ in lane)},{len(lane)},{slope//1}⟩')
        source = re.sub(r'if p.val=0 then ⟨\d+,\d+,\d+⟩ else ⟨\d+,\d+,\d+⟩',
                        f'if p.val=0 then {affine[0]} else {affine[1]}',self.template('AffineRefund'))
        self.save('AffineRefund',source)

    def refund(self):
        source = self.template('RefundChord')
        points = self.record['analytic_endpoints']
        for name,positions in [('first',(self.anchor,self.anchor+1)),
                               ('last',tuple(self.anchor+p+2*((self.span-1-p)//2) for p in (0,1)))]:
            left,right = (points[str(a)] for a in positions)
            source = re.sub(rf'(def {name}Refund \(p : Fin 2\) : ℤ := if p.val=0 then )-?\d+ else -?\d+',
                            lambda match:match[1]+f'{left} else {right}',source)
        self.save('RefundChord',source)

    def endpoints(self):
        template = (ANALYTIC/ENDPOINT_MODEL/'EndpointComputations.lean').read_text()
        raw = template[template.index('private def rawPairWord'):template.index('theorem markedEndpoint_whole')]
        whole = template[template.index('theorem pairEndpoint_whole'):template.index('theorem markedEndpoint_split')]
        split = template[template.index('theorem pairEndpoint_split'):template.index('#print axioms fastMarked_eq')]
        self.write_module('RefundComputations',[f'{self.module}.RefundChord'],
                          'open Finset BrunBudget\n\nnoncomputable section\n\n'+
                          replace_numbers(raw+whole+split,{232:self.cutoff,413:self.count})+'\nend')
        with (self.source/'pairs.tsv').open() as stream:
            pairs = list(csv.DictReader(stream,delimiter='\t'))
        price = runpy.run_path(str(ROUTE_MIRROR))['route_price']
        words = {}
        endpoints = []
        for phase in (0,1):
            finish = (self.span-1-phase)//2
            for label,step in [('first',0),('last',finish)]:
                score = self.anchor+phase+2*step
                y = self.trim+step
                values = []
                for row,(p,q,encoded) in zip(pairs,self.routes,strict=True):
                    level,error = int(row['level']),int(row['error'])
                    density = [int(row[f'profile_{i}'].split(',')[1]) for i in range(1,16)]
                    code = int(encoded)
                    _,spatial,_ = price(score,p,q,level,density,self.cutoff,code)
                    total = sum((mass-spatial)*weight//(den*y)
                                for i,(mass,weight,den) in enumerate(analytic_refund_terms(p,q,error,score+1,y,self.cutoff))
                                if code>>(46+31*phase+i)&1)
                    values.append(total)
                if y*sum(values)!=self.record['analytic_endpoints'][str(score)]:
                    raise ValueError(f'The shared signed receipts differ at {score}')
                words[score] = values
                endpoints.append((phase,label,step,score,y))
        groups = list(range(0,self.count,12))
        for start in groups:
            count = min(12,self.count-start)
            checks = []
            for phase,_,step,score,_ in endpoints:
                quote = sum(words[score][start:start+count])
                checks.append(f'theorem refund{score}_{start} : pairEndpointPart ⟨{phase},by decide⟩ '
                              f'⟨{step},by decide⟩ {start} {count}={quote} := by decide +kernel')
            self.write_module(f'RefundEndpoint{start}',[f'{self.module}.RefundComputations'],'\n\n'.join(checks))
        proof = 'noncomputable section\n\n'
        for phase,label,step,score,y in endpoints:
            ordinal = 'firstOrdinal' if label=='first' else 'terminalOrdinal'
            proof += (f'private theorem receipt{score} : analyticPairWord ⟨{phase},by decide⟩ '
                      f'({ordinal} ⟨{phase},by decide⟩)={sum(words[score])} := by\n'
                      f'  change analyticPairWord ⟨{phase},by decide⟩ ⟨{step},by decide⟩={sum(words[score])}\n'
                      '  rw [←pairEndpoint_whole]\n')
            for start in groups[:-1]:
                proof += (f'  rw [show {self.count-start}=12+{self.count-start-12} by decide,'
                          f'pairEndpoint_split,refund{score}_{start}]\n'
                          '  simp only [Nat.reduceAdd]\n')
            proof += f'  rw [refund{score}_{groups[-1]}]\n  all_goals decide\n\n'
        proof += f'''theorem commonRefund_verified (k : Fin {self.span}) :
    commonRefundChord k ≤ (trim k:ℝ)*partitionedAnalyticCredit k+(trim k:ℝ)*{self.count*10000} := by
  apply commonRefundChord_sound _ _ k
'''
        for label in ('first','last'):
            proof += '  · intro p\n    fin_cases p\n'
            for _,kind,_,score,_ in endpoints:
                if kind==label:
                    proof += f'    · rw [receipt{score}]\n      decide +kernel\n'
        self.write_module('RefundVerified',[f'{self.module}.RefundEndpoint{start}' for start in groups],
                          proof+'\n#print axioms commonRefund_verified\n\nend')

    def generate(self):
        self.data()
        self.geometry()
        self.physical()
        self.refund()
        self.endpoints()


class LocalMarkers:
    def __init__(self, source, common, fast=False, reuse_anchor=False, separated=False):
        self.source = source
        self.common = common
        self.fast = fast or reuse_anchor or separated
        self.reuse_anchor = reuse_anchor or separated
        self.separated = separated
        props = json.loads((source/'summary.json').read_text())
        variant = 'Separated' if separated else 'Shared'
        name = f'AdaptiveD9{variant}Mark{props["anchor"]}Through{props["upper"]}'
        self.band = Band(source,PANEL_INPUT,geometry_group=2,marker_geometry_width=4,module_name=name)
        if separated:
            self.band.mark_allowance += self.band.mark_norm*self.band.marker_rectangles
        self.module = f'OppermannP2.Analytic.{name}'
        self.namespace = f'OppermannP2.{name}'

    def patch(self, name, transform):
        path = self.band.output/f'{name}.lean'
        self.band.save(name,transform(path.read_text()))

    def sources(self):
        band,common = self.band,self.common
        band_shapes(self.source,marker_chunk=2,pair_chunk=16,reuse_exact_power=True,
                    panel_source=PANEL_INPUT,module_name=band.band,shape_group=4 if self.fast else 1)
        digest = sha256((self.source/'markers.tsv').read_bytes()).hexdigest()
        self.patch('Data',lambda text:f'import {common.module}.PairData\n'+re.sub(
            r'def choiceData :[^\n]+d9VariablePairData%[^\n]+',f'abbrev choiceData := {common.name}.choiceData',text)+
            f'\n-- Marker data SHA-256 {digest}\n')

        def shape_checks(text):
            text = re.sub(rf'^import {re.escape(self.module)}\.Choice\d+\n','',text,flags=re.MULTILINE)
            start,end = text.index('theorem allChoice'),text.index('#print axioms')
            proof = f'''theorem allChoice (i : ℕ) (lo : 0 ≤ i) (hi : i < {common.count}) : ChoiceCondition i :=
  {common.name}.allChoice i lo hi

'''
            return f'import {common.module}.CheckedChoices\n'+text[:start]+proof+text[end:]

        def prices(text):
            start,end = text.index('def choices'),text.index('def credit')
            proof = f'''abbrev choices := {common.name}.choices

theorem choice_sound (c : AdaptivePairRepriced.Choice) (listed : c∈choices) :
    ProfileChecked pairBank {band.cutoff} c := {common.name}.choice_sound c listed

abbrev boxKeys := {common.name}.boxKeys

'''
            return f'import {common.module}.Prices\n'+text[:start]+proof+text[end:]

        self.patch('CheckedShapes',shape_checks)
        self.patch('Prices',prices)
        self.patch('Transfer',lambda text:text.replace('] columns markerBank tables boxKeys choices markedFor',
                                                      '] columns markerBank tables markedFor'))
        if self.fast:
            self.fast_checks()
        if self.separated:
            self.patch('Data',lambda text:'import OppermannP2.Analytic.AdaptiveD9BandSeparatedColumn\n'+
                       text.replace('Extended.Checked','Extended.SeparatedChecked'))
            self.patch('FastMarkerTransfer',lambda text:text.replace('Extended.Checked','Extended.SeparatedChecked'))
            self.patch('Prices',lambda text:text.replace('bandMarkWordWith','bandMarkWordSeparated'))
            self.patch('Transfer',lambda text:text.replace('bandMarkWordWith','bandMarkWordSeparated')
                       .replace('band_marker_with','band_marker_separated').replace('Extended.Checked','Extended.SeparatedChecked'))
        for path in band.output.glob('Choice[0-9]*.lean'):
            path.unlink()
        for name in ('Readouts','Gross','PhysicalMonotone','Finish'):
            (band.output/f'{name}.lean').unlink(missing_ok=True)

    def fast_checks(self):
        band = self.band
        checked = 'AdaptiveD9CompactMarkerBank.Extended.'+('FastSeparatedChecked' if self.separated else 'FastChecked')

        def data(text):
            head = f'import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarker\n{text}'
            extension = f'''
def FastMarkCondition (i : ℕ) : Prop :=
  match columns i with
  | none => True
  | some col => {checked} markerBank {band.start} i col

attribute [local irreducible] columns

instance (i : ℕ) : Decidable (FastMarkCondition i) := by unfold FastMarkCondition; split <;> infer_instance

'''
            offset = head.index('\nend\nend')
            return head[:offset]+extension+head[offset:]

        self.patch('Data',data)
        band.save('FastMarkerTransfer',f'''import {self.module}.Data

namespace {self.namespace}

open AdaptiveD9CompactRows.MarkersAt{band.cutoff} (markerBank)
open WeightedFirstMarkedData (Column)

attribute [local irreducible] columns

theorem fastMark_sound {{i : ℕ}} (checked : FastMarkCondition i) : MarkCondition i := by
  have transfer (selection : Option Column) :
      (match selection with
       | none => True
       | some col => {checked} markerBank {band.start} i col) →
      (match selection with
       | none => True
       | some col => AdaptiveD9CompactMarkerBank.Extended.Checked markerBank {band.start} i col) := by
    cases selection with
    | none => exact id
    | some col => exact {checked}.sound
  exact transfer (columns i) checked

end {self.namespace}
''')
        groups = []
        for path in sorted(band.output.glob('Mark[0-9]*.lean')):
            if not re.fullmatch(r'Mark\d+',path.stem):
                continue
            text = path.read_text()
            pattern = r'theorem mark_(\d+) : ∀ i : Fin (\d+), MarkCondition \(\1\+i.val\) := by\n  decide \+kernel'

            def fast_check(original):
                start,size = original.groups()
                groups.append((path.stem,f'fastMark_{start}',int(start),int(size)))
                visibility = '' if self.reuse_anchor and not self.separated else 'private '
                return f'''{visibility}theorem fastMark_{start} : ∀ i : Fin {size}, FastMarkCondition ({start}+i.val) := by
  decide +kernel

theorem mark_{start} : ∀ i : Fin {size}, MarkCondition ({start}+i.val) := by
  intro i
  exact fastMark_sound (fastMark_{start} i)'''
            current,changed = re.subn(pattern,fast_check,text)
            if not changed:
                raise ValueError(f'Expected a marker check in {path}')
            band.save(path.stem,current.replace(f'import {self.module}.Data',f'import {self.module}.FastMarkerTransfer'))
        if self.reuse_anchor:
            proof = adjacent_range_check('FastMark',sorted(groups,key=lambda group:group[2]))
            if self.separated:
                opens = '\n'.join(f'open private {theorem} from {self.module}.{name}'
                                  for name,theorem,_,_ in groups)
                proof = opens+'\n\n'+proof
            self.patch('CheckedShapes',lambda text:text.replace('\n#print axioms allMark','\n'+proof+'\n#print axioms allMark'))

    def axes(self):
        band = self.band
        module = self.module
        namespace = self.namespace
        band.save('CommonChord',f'''import {module}.Prices
import {module}.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandPartitionedChord

namespace {namespace}

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength {band.span}
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin {band.span} := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ {band.span}) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ {band.span}) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)={band.start}+p.val+2*j.val ∧ trim (liftParity p j)={band.trim}+j.val :=
  coordinates {band.start} {band.trim} p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin {band.span}) : ℕ :=
  ∑ i∈Icc {band.first_marker} {band.last_marker},markedFor power k i

end
end {namespace}
''')
        self.physical_marks()
        for name in ('AnalyticRectangleCount','MarkedChord'):
            band.port(name)
        band.port('MarkerGeometryBase',{330:band.direct_anchor})
        starts = list(range(band.first_marker,band.last_marker+1,band.marker_geometry_width))
        band.geometry('MarkerGeometry',starts,band.last_marker+1)
        band.port('MarkedRounding',{127:band.mark_norm,2413:(20 if self.separated else 19)*band.mark_norm,
                                    26258654:band.mark_allowance})
        if self.separated:
            self.separated_chords()
        band.save('FastPowers',f'''import {module}.PackedPowers
import OppermannP2.Analytic.AdaptiveD9ResiduePower

namespace {namespace}

open BrunBudget

abbrev fastPackedPower := residuePower32

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  residuePower32_eq_packed AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

end {namespace}
''')
        band.gross()
        band.mark_tail()

    def separated_chords(self):
        def geometry(text):
            return ('import OppermannP2.Analytic.AdaptiveD9BandSeparatedChecks\n'+
                    text.replace('Extended.Checked','Extended.SeparatedChecked').replace(
                        'spatialSum_le_anchor_of_cells','spatialSeparated_le_anchor').replace(
                            'spatialSum ','spatialSeparatedSum ').replace('2^25','2^26'))

        def chord(text):
            start = text.index('    have resultLo')
            stop = text.index('    rw [markedFor_eq', start)
            transfer = f'''    rw [height] at cap
    obtain ⟨resultLo,resultHi⟩ := columnSeparated_envelope packedPower packedPower_envelope markerBank
      ({self.band.start}+phase.val) (2*j.val) (trim k) i col yh cut within cap fit
'''
            return (text[:start]+transfer+text[stop:]).replace('columnModel','columnSeparatedModel').replace(
                'columnSlack','columnSeparatedSlack').replace('column_convex','columnSeparated_convex').replace(
                'AdaptiveD9CompactMarkerBank.Extended.bandMarkWordWith','AdaptiveD9CompactMarkerBank.Extended.bandMarkWordSeparated').replace(
                    'simpa only [Nat.cast_mul,Nat.cast_ofNat] using And.intro resultLo resultHi',
                    'simpa only [Nat.cast_mul,Nat.cast_ofNat,AdaptiveD9CompactMarkerBank.Extended.bandMarkWordSeparated]\n'
                    '      using And.intro resultLo resultHi')

        def rounding(text):
            return text.replace('columnSlack','columnSeparatedSlack').replace('columnSeparatedSlack_tight','columnSeparatedSlack_bound').replace(
                '(by omega) col density shape','(by omega) (by omega) col ((analytic_column_size lo high found).trans (by decide)) density shape')

        self.patch('MarkerGeometryBase',lambda text:text.replace('2^25','2^26'))
        self.patch('AnalyticGeometry', geometry)
        self.patch('MarkedChord', chord)
        self.patch('MarkedRounding', rounding)

    def physical_marks(self):
        band = self.band
        first = band.last_marker+1
        final = [max(range(p,band.span,2)) for p in (0,1)]
        marks = {k:{} for k in range(band.span)}
        with (self.source/'mark-readouts.tsv').open() as stream:
            for row in csv.DictReader(stream,delimiter='\t'):
                if row['analytic']=='0':
                    marks[int(row['k'])][int(row['i'])] = int(row['bill'])
        receipts = [[sum(marks[k].values()) for k in (p,final[p])] for p in (0,1)]
        band.save('PaidReceipts',f'''import {self.module}.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace {self.namespace}

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin {band.span} := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin {band.span} := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then {receipts[0][0]} else {receipts[1][0]}
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then {receipts[0][1]} else {receipts[1][1]}

{mark_endpoint_proofs(band.span,band.cutoff,first,marks,final,chunk_size=4)}
end {self.namespace}
''')

    def endpoints(self):
        band = self.band
        model = (ANALYTIC/ENDPOINT_MODEL/'EndpointComputations.lean').read_text()
        head = model[:model.index('private def rawPairWord')]
        whole = model[model.index('theorem markedEndpoint_whole'):model.index('theorem pairEndpoint_whole')]
        split = model[model.index('theorem markedEndpoint_split'):model.index('theorem pairEndpoint_split')]
        current = (head+whole+split).replace(ENDPOINT_MODEL,band.band).replace('.SignedEndpoints','.CommonChord')
        current = current.replace('MarkersAt232',f'MarkersAt{band.cutoff}')
        current = 'import OppermannP2.Analytic.AdaptiveD9BandColumnModel\n'+current
        current = replace_numbers(current,{232:band.cutoff,9:band.span,58:band.first_marker,197:band.marker_columns})
        if self.separated:
            current = current.replace('relativeWord bandMarkWordWith','relativeWord bandMarkWordSeparated separatedWord')
            current = current.replace(
                '((withPower fastPackedPower a i r (cell col r).method).word i r (cell col r).density)',
                '(separatedWord i r (cell col r).density (withPower fastPackedPower a i r (cell col r).method))')
            current = current.replace('bandMarkWordWith','bandMarkWordSeparated').replace('spatialSum','spatialSeparatedSum')
        if self.reuse_anchor:
            current = self.endpoint_anchor(current)
        band.save('EndpointComputations',current+f'end\nend {self.namespace}\n')
        words = {int(k):v['marks'] for k,v in json.loads((self.source/'endpoint-components.json').read_text()).items()}
        indices = sorted(words)
        width = band.marker_columns
        if len(indices)!=4 or any(len(values)!=width for values in words.values()):
            raise ValueError(f'Unexpected endpoint component count at {self.source}')
        column_cells = [0]*width
        for line in (self.source/'markers.tsv').read_text().splitlines():
            kind,index,*_ = line.split()
            if kind=='cell':
                column_cells[int(index)-band.first_marker] += 1
        blocks = []
        start,used = 0,0
        for index,cells in enumerate(column_cells):
            if used+cells>620:
                blocks.append((start,index-start))
                start,used = index,0
            used+=cells
        blocks.append((start,width-start))
        imports = []
        for start,count in blocks:
            name = f'MarkedEndpoint{start}'
            imports.append(f'import {self.module}.{name}')
            checks = []
            for k in indices:
                checks.append(f'theorem mark{k}_{start} : markedEndpointPart ⟨{k},by decide⟩ '
                              f'{band.first_marker+start} {count}={sum(words[k][start:start+count])} := by decide +kernel')
            band.save(name,f'import {self.module}.EndpointComputations\n\nnamespace {self.namespace}\n\n'
                      'set_option Elab.async false\nset_option maxRecDepth 60000\nset_option maxHeartbeats 0\n\n'+
                      '\n\n'.join(checks)+f'\n\nend {self.namespace}\n')
        retained = {f'MarkedEndpoint{start}' for start,_ in blocks}
        for path in band.output.glob('MarkedEndpoint[0-9]*.lean'):
            if path.stem not in retained and re.fullmatch(r'MarkedEndpoint\d+',path.stem):
                path.unlink()
        readout = '\n'.join(imports)+f'''\n\nnamespace {self.namespace}

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private theorem certifiedMarkedConcat (k : Fin {band.span})
    (start count tail firstAmount nextAmount total : ℕ)
    (first : markedEndpointPart k start count=firstAmount)
    (next : markedEndpointPart k (start+count) tail=nextAmount)
    (sum : firstAmount+nextAmount=total) : markedEndpointPart k start (count+tail)=total := by
  calc
    _ = markedEndpointPart k start count+markedEndpointPart k (start+count) tail :=
      markedEndpoint_split k start count tail
    _ = firstAmount+nextAmount := congrArg₂ (fun x y : ℕ => x+y) first next
    _ = total := sum

'''
        for k in indices:
            row = f'⟨{k},by decide⟩'
            readout += f'theorem endpoint{k} : analyticMarkedFor packedPower {row}={sum(words[k])} := by\n'
            for start,count in reversed(blocks):
                index = band.first_marker+start
                accumulated = sum(words[k][start:])
                readout += f'  have totalAt{start} : markedEndpointPart {row} {index} {width-start}={accumulated} :=\n'
                if start+count==width:
                    readout += f'    mark{k}_{start}\n'
                else:
                    block = sum(words[k][start:start+count])
                    readout += (f'    certifiedMarkedConcat {row} {index} {count} {width-start-count} '
                                f'{block} {accumulated-block} {accumulated} '
                                f'mark{k}_{start} totalAt{start+count} (by decide)\n')
            readout += f'  exact (markedEndpoint_whole {row}).symm.trans totalAt0\n\n'
        band.save('MarkedTotals',readout+f'end\nend {self.namespace}\n')
        model = (ANALYTIC/LOCAL_MODEL/'MarkerChord.lean').read_text()
        model = model[model.index('def firstMarked'):].replace(LOCAL_MODEL,band.band)
        _,body = model.split('def markLeft',1)
        finals = [r['a']-band.start for r in band.terminal]
        phase_words = [sum(words[k]) for k in (0,1,*finals)]
        readout = f'''import {self.module}.MarkedTotals
import {self.module}.MarkedRounding

namespace {self.namespace}

open AdaptiveD9BandAxes

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

attribute [local irreducible] analyticMarkedFor markedModel markedSlack

def firstMarked (p : Fin 2) : ℕ := if p.val=0 then {phase_words[0]} else {phase_words[1]}
def lastMarked (p : Fin 2) : ℕ := if p.val=0 then {phase_words[2]} else {phase_words[3]}

'''
        body = re.sub(r'\bendpoint(\d+)\b',lambda m:'endpoint'+str({14:finals[0],15:finals[1]}.get(int(m[1]),int(m[1]))),body)
        body = re.sub(r'⟨(14|15),by decide⟩',lambda m:f'⟨{finals[int(m[1])-14]},by decide⟩',body)
        band.save('MarkerChord',readout+'def markLeft'+replace_numbers(body,{16:band.span,1104:band.trim,
                  1020:4*band.last_marker,43746552:band.mark_allowance}))

    def endpoint_anchor(self, source):
        band = self.band
        kind = 'FastSeparatedChecked' if self.separated else 'FastChecked'
        source = 'import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarkerAnchor\n'+source
        start = source.index('def fastMarked (')
        end = source.index('private theorem fastMarkedOn_eq',start)
        source = source[:start]+source[end:]
        start = source.index('theorem fastMarked_eq')
        end = source.index('def markedEndpointPart',start)
        return source[:start]+f'''attribute [local irreducible] columns

private def anchorMarkedOn (k : Fin {band.span}) (i : ℕ) : Option Column→ℕ
  | none => fastMarkedOn k i none
  | some col => AdaptiveD9IntegratedMarker.harmonic {band.cutoff} (trim k) i (relativeWord markerBank col.level)+
      productWord (capWord {band.cutoff} (trim k) i) (anchorSpatial {band.cutoff} col)

def fastMarked (k : Fin {band.span}) (i : ℕ) : ℕ :=
  if k.val=0 ∧ i∈Icc {band.first_marker} {band.last_marker} then anchorMarkedOn k i (columns i)
  else fastMarkedOn k i (columns i)

private theorem anchorMarked_eq (k : Fin {band.span}) (i : ℕ) (atStart : k.val=0)
    (inside : i∈Icc {band.first_marker} {band.last_marker}) :
    anchorMarkedOn k i (columns i)=fastMarkedOn k i (columns i) := by
  have fit := mem_Icc.mp inside
  have checked := allFastMark i fit.1 (by have last := fit.2; omega)
  have height : localHeight k={band.start} := by unfold localHeight; omega
  have transfer (selection : Option Column) (ready : match selection with
      | none => True
      | some col => AdaptiveD9CompactMarkerBank.Extended.{kind} markerBank {band.start} i col) :
      anchorMarkedOn k i selection=fastMarkedOn k i selection := by
    cases selection with
    | none => rfl
    | some col =>
      have exactSum : fastSpatialMarks (localHeight k) i col=anchorSpatial {band.cutoff} col := by
        rw [fastSpatialMarks_eq_fast,height]
        exact AdaptiveD9CompactMarkerBank.Extended.{kind}.spatialSum_eq ready
      simp only [anchorMarkedOn,fastMarkedOn,exactSum]
  exact transfer (columns i) checked

theorem fastMarked_eq (k : Fin {band.span}) (i : ℕ) : fastMarked k i=markedFor packedPower k i := by
  unfold fastMarked
  split
  · rename_i first
    exact (anchorMarked_eq k i first.1 first.2).trans (fastMarkedOn_eq k i (columns i))
  · exact fastMarkedOn_eq k i (columns i)

'''+source[end:]

    def verified(self):
        band,common = self.band,self.common
        offset = band.start-common.anchor
        floor = band.floor-1_000_000
        allowance = band.mark_allowance+common.count*10000
        if floor<=allowance or offset%2 or band.stop>common.stop:
            raise ValueError(f'The local marking window does not fit at {self.source}')
        model = band.template('Endpoint')
        split = model[model.index('private theorem mark_split'):model.index('theorem endpoint_margin_floor')]
        split = replace_numbers(split,band.changes)
        proof = f'''import {self.module}.MarkerChord
import {self.module}.PhysicalGross
import {self.module}.PhysicalTail
import {self.module}.Transfer
import {common.module}.RefundVerified
import {common.module}.AffineRefund

namespace {self.namespace}

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9BandAxes (phase)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

abbrev globalIndex (k : Fin {band.span}) : Fin {common.span} :=
  AdaptiveD9BandAxes.translate {offset} (by decide) k

private theorem height_eq (k : Fin {band.span}) : {common.name}.localHeight (globalIndex k)=localHeight k := by
  unfold {common.name}.localHeight localHeight
  simp only [globalIndex,AdaptiveD9BandAxes.translate]
  omega

private theorem trim_eq (k : Fin {band.span}) : {common.name}.trim (globalIndex k)=trim k := by
  unfold {common.name}.trim trim
  simp only [globalIndex,AdaptiveD9BandAxes.translate]
  omega

private theorem width_eq (k : Fin {band.span}) : {common.name}.K (globalIndex k)=K k := by
  unfold {common.name}.K K
  rw [height_eq k]

private theorem tables_eq (k : Fin {band.span}) : {common.name}.tables (globalIndex k)=tables k := by
  funext v
  unfold {common.name}.tables tables
  rw [height_eq k]

private theorem credit_eq (k : Fin {band.span}) : {common.name}.credit (globalIndex k)=credit k := by
  unfold {common.name}.credit credit
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k]

{split.rstrip()}

theorem margin_floor (k : Fin {band.span}) :
    ({floor}:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      {common.name}.physicalPairAffineLower (globalIndex k)-(trim k:ℝ)*1-
      localMarkChord k+{common.name}.commonRefundChord (globalIndex k) := by
  have first_eq (q : Fin {common.span}) : q={common.name}.firstPhysicalHeight (phase q) ↔ q.val<2 := by
    have position : ({common.name}.firstPhysicalHeight (phase q)).val=q.val%2 := rfl
    rw [Fin.ext_iff,position]
    omega
  simp only [{common.name}.physicalPairAffineLower,first_eq]
  fin_cases k <;> norm_num [physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
    physicalMarkEnvelope,localMarkChord,markLeft,markRight,firstMarked,lastMarked,
    {common.name}.affineRefundReceipt,
    {common.name}.commonRefundChord,{common.name}.firstRefund,{common.name}.lastRefund,
    {common.name}.firstPhysicalHeight,{common.name}.trim,{common.name}.localHeight,
    AdaptiveD9BandAxes.bandChord,AdaptiveD9BandAxes.chord,AdaptiveD9BandAxes.phase,AdaptiveD9BandAxes.ordinal,
    AdaptiveD9BandAxes.axisLength,AdaptiveD9BandAxes.translate,AdaptiveD9BandAxes.first,AdaptiveD9BandAxes.last,
    AdaptiveD9BandAxes.lift,globalIndex,liftParity,terminalOrdinal,
    firstPhysicalHeight,lastPhysicalHeight,firstMarkPrice,lastMarkPrice,localHeight,trim]

theorem verified {{n : ℕ}} (lo : 2^{band.start} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{band.stop}) : HoldsAt n := by
  refine of_margin_with packedPower packedPower_certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physicalMark := physical_mark_tail k
  have physicalPair := {common.name}.physicalPairAffineLower_sound (globalIndex k)
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k] at physicalPair
  have analysis := {common.name}.commonRefund_verified (globalIndex k)
  rw [trim_eq k] at analysis
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split packedPower k) : (_:ℝ) ≤ _) yp.le
  have refunds_nat := {common.name}.partitioned_credit_le (globalIndex k)
  rw [height_eq k,trim_eq k,width_eq k,tables_eq k,credit_eq k] at refunds_nat
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr refunds_nat : (_:ℝ) ≤ _) yp.le
  have charged := localMarkChord_sound k
  have margin := margin_floor k
  have room : 0<({floor-allowance}:ℝ)*trim k := mul_pos (by norm_num) yp
  have positive : (0:ℝ) < (trim k:ℝ)*(marginFor packedPower k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,mul_add,mul_sub,Nat.cast_ofNat] at marks refunds ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physicalMark,physicalPair,analysis,marks,refunds,charged,margin,room]
  exact_mod_cast (mul_pos_iff_of_pos_left yp).mp positive

#print axioms margin_floor
#print axioms verified

end
end {self.namespace}
'''
        if (band.output/'MarginQuadratic.lean').is_file():
            start = proof.index(' := by\n',proof.index('theorem margin_floor '))
            stop = proof.index('\ntheorem verified ',start)
            proof = (f'import {self.module}.MarginQuadratic\n'+proof[:start]+
                     ' :=\n  margin_floor_quadratic k\n'+proof[stop:])
        band.save('Verified',proof)

    def generate(self):
        self.sources()
        self.axes()
        self.endpoints()
        self.verified()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--band',choices=('2293-2325','2325-2354'),action='append')
    parser.add_argument('--markers',action='store_true')
    parser.add_argument('--fast-markers',action='store_true',help='check stored powers with the certified residue table')
    parser.add_argument('--reuse-initial-mark',action='store_true',help='reuse the stored spatial words at the first marker endpoint')
    parser.add_argument('--separated-archive',type=Path,help='reuse a checked D8 head for a separated D7 marker replay')
    args = parser.parse_args()
    if args.separated_archive is not None:
        source = args.separated_archive.resolve()
        records = json.loads((source.parent.parent/'scout.json').read_text())
        record, = (row for row in records if f'{row["start"]}-{row["end"]}' == source.name)
        key = source.name
        common = CommonRefund(ARCHIVE/key/'common')
        for filename in ('summary.json','pairs.tsv'):
            if (source/'common'/filename).read_bytes() != (common.source/filename).read_bytes():
                raise ValueError('The separated replay must reuse the existing D8 head byte for byte')
        marker_bands = []
        for first, last in zip(record['edges'],record['edges'][1:]):
            marker = LocalMarkers(source/f'{first}-{last}',common,separated=True)
            marker.generate()
            marker_bands.append(marker)
        join(marker_bands,'Separated')
        return
    locals_to_join = []
    spans = args.band or ('2293-2325','2325-2354')
    recipes = json.loads((ARCHIVE.parent/'chords-six.json').read_text())
    selected = {f'{record["start"]}-{record["end"]}':record['edges'] for record in recipes}
    for span in spans:
        common = CommonRefund(ARCHIVE/span/'common')
        common.generate()
        if args.markers:
            edges = selected[span]
            block_proofs = []
            for start,stop in zip(edges,edges[1:]):
                source = ARCHIVE/span/f'{start}-{stop}'
                marker = LocalMarkers(source,common,fast=args.fast_markers,reuse_anchor=args.reuse_initial_mark)
                marker.generate()
                block_proofs.append(marker)
            if span=='2293-2325':
                join(block_proofs)
            locals_to_join.extend(block_proofs)
    if locals_to_join and len(spans)==2:
        join(locals_to_join)


def join(markers, variant='Shared'):
    for lower,upper in zip(markers,markers[1:]):
        if lower.band.stop!=upper.band.start:
            raise ValueError('The local marking intervals do not meet')
    first,last = markers[0].band,markers[-1].band
    directory = f'AdaptiveD9{variant}{first.start}Through{last.stop}'
    namespace = f'OppermannP2.{directory}'
    imports = '\n'.join(f'import {marker.module}.Verified' for marker in markers)
    proof = f'''{imports}

namespace {namespace}

theorem verified {{n : ℕ}} (lo : 2^{first.start} ≤ (n^2+2*n)^4)
    (hi : (n^2+2*n)^4 < 2^{last.stop}) : HoldsAt n := by
'''
    lower = 'lo'
    for marker in markers[:-1]:
        stop = marker.band.stop
        proof += (f'  by_cases before{stop} : (n^2+2*n)^4 < 2^{stop}\n'
                  f'  · exact {marker.namespace}.verified {lower} before{stop}\n')
        lower = f'(le_of_not_gt before{stop})'
    proof += f'''  exact {markers[-1].namespace}.verified {lower} hi

def intervalStart : ℕ := {first.summary['rows'][0]['lower']}
def intervalStop : ℕ := {last.summary['rows'][-2]['upper']+1}

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {{n : ℕ}} (lo : intervalStart ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {{x y : ℕ}} (order : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left order 2) (Nat.mul_le_mul_left 2 order)) 4
  have first : 2^{first.start} ≤ (intervalStart^2+2*intervalStart)^4 := by decide +kernel
  have last : ((intervalStop-1)^2+2*(intervalStop-1))^4 < 2^{last.stop} := by decide +kernel
  have before : n ≤ intervalStop-1 := by omega
  exact verified (first.trans (monotone lo)) ((monotone before).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end {namespace}
'''
    path = ANALYTIC/directory/'Verified.lean'
    path.parent.mkdir(exist_ok=True)
    if not path.is_file() or path.read_text()!=proof:
        path.write_text(proof)


if __name__=='__main__':
    main()
