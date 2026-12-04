#!/usr/bin/env python3
"""Regenerate a fixed-cutoff 374 wide band from archived exact numerical inputs."""

import argparse
import gzip
import json
import re
from pathlib import Path
from struct import iter_unpack, unpack_from

import gen_d9_run_table as runs
from gen_d9_coarse_band import rectangle_quote
from gen_d9_power_registry import lean_source, packed_source
from gen_terminal_1837_spatial import exponents, fraction, product
from gen_terminal_bands import Band, Q, ceil, emit_numbers, replace_proof_block, substitute_integers, weighted
from scout_d9_component_moments import prefix_quote
from scout_d9_geometric_runs import grouped_rows, run_price


ROOT = Path(__file__).resolve().parents[1]
ANALYTIC = ROOT / "OppermannP2" / "Analytic"
ARCHIVE = ROOT / "data" / "d9-wide"
PHYSICAL = ARCHIVE / "cutoff374"


def receipt_inputs(height, band, levels, profiles, raw):
    registry = {}
    norm = fraction(248 * band.z, 400)

    def add_power(exponent, denominator, word):
        key = exponent * (32 // denominator)
        registry[key] = min(word, registry.get(key, word))


    def install_prices(i, receipt, level):
        start, count, mode, shift, *_ = receipt
        if mode == 5:
            return
        last = start + count - 1
        density = fraction(623, 1000) if last >= 15 else Q
        slack = (level + 3) // 4 - last
        if slack <= 15:
            assert count == 1
            density = min(density, profiles[slack][level])
        data, end_word, _ = rectangle_quote(mode, shift, i, last, 4 * height, density)
        assert end_word == receipt[4]
        if mode == 0:
            exponent = 8 * (i + last) - 4 * height
            add_power(exponent, 8, data[1])
            add_power(exponent, 4, data[2])
            return
        p, t = (i, last) if mode in (2, 4) else (last, i)
        b = shift if mode in (3, 4) else p
        u, v, w = exponents(4 * height, p, t, b)
        add_power(u, 8, data[2])
        add_power(v, 32, data[3])
        add_power(w, 32, data[4])
        add_power(b - p, 1, data[5])
        if mode == 4:
            add_power(-b, 8, data[6])


    def bundle_prefix(i, row, level):
        q = (level + 3) // 4
        output = []
        if row[0][2] == 5:
            output.append(row[0])
            row = row[1:]
        count = 0
        search = True
        while row and search:
            first = row[0][0]
            end = min(q - 16, 14 if first < 15 else q - 16)
            density = fraction(623, 1000) if first >= 15 else Q
            for at, receipt in enumerate(row):
                last = receipt[0] + receipt[1] - 1
                if last > end:
                    break
                mode, shift, word = prefix_quote(height, i, last, density)
                if word > 4096:
                    break
                count = at + 1
            if not count:
                break
            last = row[count - 1][0] + row[count - 1][1] - 1
            mode, shift, word = prefix_quote(height, i, last, density)
            data, check, roots = rectangle_quote(mode, shift, i, last, 4 * height, density)
            assert check == word
            output.append((first, last - first + 1, mode, shift, word, run_price(word, first, last, mode, shift), *roots))
            row = row[count:]
            count = 0
            search = first < 15 and bool(row) and row[0][0] >= 15
        return output + row


    receipt_lines = []
    total = 0
    rows = grouped_rows(height, band.z, band.y, profiles, raw)
    for (i, receipts), level in zip(rows, levels, strict=True):
        receipts = bundle_prefix(i, receipts, level)
        for receipt in receipts:
            install_prices(i, receipt, level)
            receipt_lines.append(' '.join(map(str, (i, *receipt))) + '\n')
        debit = sum(receipt[5] for receipt in receipts)
        total += product(fraction(band.y - max(band.z, 4*i), band.y), product(norm, debit))
    return registry, total, ''.join(receipt_lines), len(receipt_lines)


def harmonic_groups(band, levels, a8):
    words = unpack_from("<28252Q", a8, 28252 * 8)
    gross = [
        ceil(weighted(max(4 * band.z, 16 * i), min(4 * band.y, 16 * (i + 1)), band.y)
             * (Q + ceil(words[level], 32)), Q)
        for i, level in enumerate(levels, band.first_bit)
    ]
    return [sum(gross[i:i+32]) for i in range(0, len(gross), 32)]


def reuse_power_quotes(text, old_heights, analytic):
    needle='theorem checked : checkPowerRegistry entries=true := by decide +kernel'
    if needle not in text:
        raise ValueError('expected directed powers with a standalone check')

    def prices(source):
        return re.findall(r'⟨(-?\d+),(\d+)⟩',source.split('private def indexWords')[0])

    old_sets=[set(prices((analytic/f'BrunPowerRegistry{height}.lean').read_text())) for height in old_heights]
    entries=prices(text)
    tags=[next((i for i,old in enumerate(old_sets) if entry in old),len(old_sets)) for entry in entries]
    last=len(old_heights)
    fresh=[entry for entry,tag in zip(entries,tags,strict=True) if tag==last]
    fresh_lean=',\n'.join(f'  ⟨{m},{word}⟩' for m,word in fresh)
    tag_lean=',\n'.join('  '+', '.join(map(str,tags[i:i+32])) for i in range(0,len(tags),32))
    sources=[
        (str(p),f'Registry{p}.entries',f'Registry{p}.checked') for p in old_heights
    ]+[('Fresh','freshEntries','fresh_checked')]
    subproofs='\n'.join(
        f'''private theorem from{name} : List.Sublist (bySource {tag}) {values}.toList :=
  List.isSublist_iff_sublist.mp (by decide +kernel)
''' for tag,(name,values,_) in enumerate(sources)
    )
    branches='\n'.join(
        f'  · exact List.all_eq_true.mp {proof} sourceEntry (from{name}.subset source)'
        for name,_,proof in sources
    )
    proof=f'''private def freshEntries : Array PowerEntry := #[
{fresh_lean}
]

private theorem fresh_checked : checkPowerRegistry freshEntries=true := by decide +kernel

private def sourceTags : List ℕ := [
{tag_lean}
]

private def taggedEntries : List (PowerEntry × ℕ) := entries.toList.zip sourceTags

private def bySource (tag : ℕ) : List PowerEntry :=
  ((taggedEntries.filter fun pair => pair.2==tag).map Prod.fst)

private theorem tags_cover : taggedEntries.map Prod.fst=entries.toList := by decide +kernel

private theorem tags_fit : taggedEntries.all (fun pair => decide (pair.2<{last+1}))=true := by decide +kernel

{subproofs}
/-- Prior registries certify the unchanged directed prices. -/
theorem checked : checkPowerRegistry entries=true := by
  unfold checkPowerRegistry
  rw [List.all_eq_true]
  intro entry member
  rw [← tags_cover] at member
  obtain ⟨⟨sourceEntry,tag⟩, tagged, same⟩ := List.mem_map.mp member
  rcases same with rfl
  have tagBound : tag<{last+1} := of_decide_eq_true (List.all_eq_true.mp tags_fit _ tagged)
  have source : sourceEntry∈bySource tag :=
    List.mem_map.mpr ⟨(sourceEntry,tag), List.mem_filter.mpr ⟨tagged,by simp⟩,rfl⟩
  interval_cases tag
{branches}'''
    imports=''.join(f'import OppermannP2.Analytic.BrunPowerRegistry{h}\n' for h in old_heights)
    return text.replace('import OppermannP2.Analytic.BrunPowerRegistry\n',imports,1).replace(needle,proof)

def deep_bank_source(analytic):
    source = (analytic / 'D9TerminalPairsBank926Wide.lean').read_text()
    old_bank = (analytic / 'D9TerminalPairs926.lean').read_text()
    rows = re.findall(r'  packedLowerTail% (.*?), 6120', old_bank)
    if len(rows) != 31:
        raise ValueError('expected the 31 aligned physical rows from the H926 bank')
    start = source.index('private def firstTails')
    end = source.index('private theorem firstTails_checked')
    tails = ',\n'.join(f'  packedLowerTail% {row}, 5800' for row in rows[:23])
    source = source[:start] + f'private def firstTails : Fin 23 → ℕ := ![\n{tails}]\n\n' + source[end:]
    source = source.replace('D9Terminal.H926Wide', 'D9Terminal.SharedZ374')
    source = source.replace('Read the leading rows of the checked height-926 pair bank across the new band.',
                            'Read the first twenty-two rows of the checked height-926 pair bank from address 5800.')
    return substitute_integers(source, {6000: 5800, 15: 23, 14: 22})


def refund_quote(name, height, mark, columns, row_prices):
    row_word = f'shortPairRow 374 {height} {4 * (height + 1)} {mark} {columns}'
    chunks = []
    total = 0
    for index, low in enumerate(range(0, len(row_prices), 2)):
        high = min(low+2, len(row_prices))
        amount = sum(row_prices[low:high])
        chunk = f'{name}_chunk{index}'
        chunks.append(f'''private theorem {chunk} :
    (∑ i∈Finset.Ico {low} {high},{row_word} i)={amount} := by
  decide +kernel
''')
        prefix = f'{name}_prefix{index}'
        if index == 0:
            proof = f'  {chunk}'
        else:
            proof = f'''  by rw [←sum_Ico_consecutive ({row_word}) (by decide : 0 ≤ {low})
      (by decide : {low} ≤ {high}),{name}_prefix{index-1},{chunk}]'''
        total += amount
        chunks.append(f'''private theorem {prefix} :
    (∑ i∈Finset.Ico 0 {high},{row_word} i)={total} :=
{proof}
''')
    chunks.append(f'''private theorem {name} :
    {total} ≤ ∑ i∈range {len(row_prices)},{row_word} i := by
  rw [←Nat.Ico_zero_eq_range]
  exact {prefix}.ge
''')
    return '\n'.join(chunks)


def generate(height, check, packed_sequential_out=None):
    analytic = ANALYTIC
    evidence = ARCHIVE / str(height)
    choice = json.loads((evidence / 'certificate.json').read_text())
    H, Z, Y, E, M = (choice[k] for k in ('anchor', 'z', 'y', 'spatial', 'harmonic'))
    if H != height or Z != 374:
        raise ValueError("the archived anchor or cutoff does not match this generator")
    artifact = f'{height}Wide'
    bank_artifact = choice.get('physical_bank', '926Wide')
    if bank_artifact not in ('926Wide', '374Deep'):
        raise ValueError(f'unknown cutoff-374 bank {bank_artifact}')
    bank_namespace = 'H926Wide' if bank_artifact == '926Wide' else 'SharedZ374'
    row_count = 14 if bank_artifact == '926Wide' else 22
    path = choice['path']
    first, last = path[0], path[-1]
    band = Band(H, first[1], Z, Y, 8, 608)
    prefix = band.first_bit

    def emit(path, source):
        if path.exists() and path.read_text() == source:
            return
        if check:
            raise ValueError(f'generated source differs from {path.relative_to(ROOT)}')
        path.write_text(source)

    def emit_module(module, source):
        emit(analytic / f'{module}.lean', source)

    if bank_artifact == '374Deep':
        emit_module('D9TerminalPairsBank374Deep', deep_bank_source(analytic))

    levels = [j for j, in iter_unpack('<H', (evidence / f'terminal-{H}.levels').read_bytes())]
    density = {int(k): v for k, v in json.loads(gzip.decompress((PHYSICAL / 'density.json.gz').read_bytes())).items()}
    with gzip.open(evidence / f'{4 * H}.raw.gz', 'rt') as raw:
        rows = (tuple(map(int, line.split())) for line in raw)
        registry, total, receipts, count = receipt_inputs(H, band, levels, density, rows)
    if total != E:
        raise ValueError(f'spatial debit {total} differs from archived {E}')
    emit(ROOT / 'data' / f'd9-coarse-{artifact}.runs.tsv', receipts)
    harmonic = harmonic_groups(band, levels, gzip.decompress((PHYSICAL / 'a8-374.bin.gz').read_bytes()))
    if sum(harmonic) != M:
        raise ValueError(f'harmonic debit {sum(harmonic)} differs from archived {M}')

    power_source = lean_source(artifact, registry)
    old_registries = ['871', '882', '892']
    old_registries += [f'{past}Wide' for past in (926, 941, 956, 972, 987, 1001, 1014, 1026, 1037, 1048, 1058) if past < height]
    emit_module(f'BrunPowerRegistry{artifact}', reuse_power_quotes(power_source, old_registries, analytic))
    emit_module(f'D9PackedPowerBank{artifact}', packed_source(artifact, registry))
    if packed_sequential_out is not None:
        if packed_sequential_out.resolve() == (analytic / f'D9PackedPowerBank{artifact}.lean').resolve():
            raise ValueError('write the sequential proof to a separate path')
        packed_sequential_out.write_text(packed_source(artifact, registry, sequential=True))
    levels = ', '.join(map(str, levels))
    emit_module(f'D9CoarseLevels{artifact}', f'''import OppermannP2.Analytic.D9TerminalSpatial

namespace OppermannP2.D9Terminal.H{artifact}

def anchor : Anchor := ⟨{H},{Z},{Y}⟩
private def levelsData : Array ℕ := #[{levels}]
def level (i : ℕ) : ℕ := levelsData[i-{prefix}]?.getD 0

end OppermannP2.D9Terminal.H{artifact}
''')
    profiles=(analytic/'D9CoarseProfiles926.lean').read_text()
    profiles=profiles.replace('D9CoarseGeometry926',f'D9CoarseLevels{artifact}')
    profiles=profiles.replace('D9CoarseLevels926\n',f'D9CoarseLevels{artifact}\n')
    profiles=profiles.replace('H926',f'H{artifact}').replace('pilot','band')
    emit_module(f'D9CoarseProfiles{artifact}', profiles)
    nums=emit_numbers(band,harmonic,{
        1860:H,1883:first[1],751:Z,3672:Y,187:prefix,897:band.split,
        8415559599086:M,130440308853:first[4],
    },str(E))
    nums=nums.replace(f'TerminalSpatialReplay.D9TerminalSpatialInput{H}',f'OppermannP2.Analytic.D9CoarseLevels{artifact}')
    nums=nums.replace(f'OppermannP2.Analytic.D9TerminalSpatialInput{H}',f'OppermannP2.Analytic.D9CoarseLevels{artifact}')
    nums=nums.replace(f'D9Terminal.H{H}',f'D9Terminal.H{artifact}')
    nums=replace_proof_block(nums,'theorem positive_height','#print axioms harmonic_exact','')
    nums=nums.replace('#print axioms positive_height\n','')
    nums=nums.replace('terminal374Snapshot%', f'terminal374H{artifact}Snapshot%')
    nums=nums.replace('terminal374Upper%', f'terminal374H{artifact}Upper%')
    emit_module(f'D9TerminalNumbers{artifact}', nums)

    anchor,cutoff,firstBit,stop,name,words=runs.load_words(artifact)
    assert sum(words)==E and anchor==H and cutoff==Z
    emit_module(f'D9RunTableBase{artifact}',runs.emit_base(artifact,artifact,anchor,firstBit,stop,name,8))
    emit_module(f'D9RunTableFast{artifact}',runs.emit_fast(artifact,artifact,anchor))
    parts=[]
    for k,at in enumerate(range(firstBit,stop,24)):
        end=min(stop,at+24)
        emit_module(f'D9RunTable{artifact}P{k}',runs.emit_part(artifact,k,at,words[at-firstBit:end-firstBit],True))
        parts.append((at,end))
    emit_module(f'D9RunTable{artifact}',runs.emit_table(artifact,anchor,cutoff,artifact,firstBit,stop,words,parts))
    print(f'{artifact} {count} receipts, {len(registry)} powers, {len(parts)} batches, E={E}, M={M}')

    if artifact == bank_artifact:
        bank_src=(analytic/'D9TerminalPairsBank871.lean').read_text()
        bank_src=bank_src.replace('import OppermannP2.Analytic.D9TerminalPairs829','import OppermannP2.Analytic.D9TerminalPairs926')
        start=bank_src.index('private def firstTails')
        end=bank_src.index('private theorem firstTails_checked')
        old_bank=(analytic/'D9TerminalPairs926.lean').read_text()
        matches=re.findall(r'  packedLowerTail% (.*?), 6120',old_bank)
        assert len(matches)==31
        chosen=',\n'.join(f'  packedLowerTail% {m}, 6000' for m in matches[:row_count+1])
        bank_src=bank_src[:start]+f'private def firstTails : Fin {row_count+1} → ℕ := ![\n{chosen}]\n\n'+bank_src[end:]
        bank_src=bank_src.replace('TerminalAlignedH829','TerminalAlignedH926').replace('open H829 (bank)','open H926 (bank)')
        bank_src=bank_src.replace('OppermannP2.D9Terminal.H871',f'OppermannP2.D9Terminal.H{artifact}')
        bank_src=bank_src.replace('Read the original aligned pair bank far enough down to cover height 904.', 'Read the leading rows of the checked height-926 pair bank across the new band.')
        bank_src=substitute_integers(bank_src,{6100:6000,336:368,12:row_count+1,11:row_count,42:46,64:31})
        emit_module(f'D9TerminalPairsBank{artifact}', bank_src)
    pair=(analytic/'D9TerminalPairs871.lean').read_text()
    pair=substitute_integers(pair,{
        871:H,341:Z,1718:Y,3484:4*H,3488:4*(H+1),133:choice['refund_cols'][str(H)],193772332152:first[4],11:row_count,
    })
    pair=pair.replace(f'D9TerminalPairsBank{H}',f'D9TerminalPairsBank{bank_artifact}').replace(f'D9Terminal.H{H}',f'D9Terminal.H{artifact}')
    pair=pair.replace('first eleven rows','leading rows')
    if artifact != bank_artifact:
        pair = pair.replace('open Finset FineD9 SievePointwise',
                            f'open Finset FineD9 SievePointwise\nopen {bank_namespace} (shortPairRow shortPair_refund_read)')
    row_quotes = choice.get('refund_rows', {})
    if bank_artifact == '374Deep':
        for h, _, _, refund_at, credit, _ in path:
            if h == refund_at:
                rows = row_quotes[str(h)]
                if len(rows) != row_count or sum(rows) != credit:
                    raise ValueError(f'invalid row quotes for refund at height {h}')
        pair = replace_proof_block(pair, 'private theorem pair_quote', 'theorem refund_read',
            refund_quote('pair_quote', H, Y, choice['refund_cols'][str(H)], row_quotes[str(H)]))
    emit_module(f'D9TerminalPairs{artifact}', pair)
    def low_tail(past):
        return (band.address(past-1)+3)//4
    def top_tail(past):
        return low_tail(past)+4*band.split+1
    base=(analytic/'D9CoarseVerified871.lean').read_text()
    base=substitute_integers(base,{
        871:H,872:first[1],1718:Y,341:Z,409:band.split,3484:4*H,7115:top_tail(first[1]),
        8420071234629:M,162464052345:E,193772332152:first[4],2220032315:first[2],
        253:286,192:256,61:30,
    })
    base=base.replace('MiddleQuarter280.seed_checked','MiddleQuarter344.seed_checked')
    for k in ('D9RunTable','D9TerminalNumbers','D9TerminalPairs','D9Terminal.H'):
        base=base.replace(f'{k}{H}',f'{k}{artifact}')
    emit_module(f'D9CoarseVerified{artifact}', base)

    scaled=(analytic/'D9CoarseScaled871.lean').read_text()
    preamble=scaled[:scaled.index('private theorem charge879')]
    cell=scaled[scaled.index('private theorem verified_scaled_cell'):scaled.index('theorem verified_after872_height')]
    changes={
        871:H,882:last[1],1718:Y,341:Z,409:band.split,430:band.end_bit,324:choice['marks'],85:prefix,
        5458:low_tail(last[1]),7095:top_tail(last[1]),8420071234629:M,162464052345:E,
    }
    preamble=substitute_integers(preamble,changes)
    cell=substitute_integers(cell,changes)
    for k in ('D9CoarseVerified','D9Terminal.H','Registry'):
        preamble=preamble.replace(f'{k}{H}',f'{k}{artifact}')
    preamble = preamble.replace(f'D9TerminalPairsBank{H}', f'D9TerminalPairsBank{bank_artifact}')
    if artifact != bank_artifact:
        preamble = preamble.replace('open Finset FineD9 SievePointwise',
                                    f'open Finset FineD9 SievePointwise\nopen {bank_namespace} (shortPairRow shortPair_refund_read)')
    refunds=[]
    for h,past,margin,use,F,S in path[1:]:
        if h!=use:
            continue
        j=4*(h+1)
        cols=choice['refund_cols'][str(h)]
        quote = refund_quote(f'charge{h}', h, Y, cols, row_quotes[str(h)]) if row_quotes else f'''private theorem charge{h} :
    {F} ≤ ∑ i∈range {row_count},shortPairRow {Z} {h} {j} {Y} {cols} i := by
  decide +kernel
'''
        refunds.append(quote+f'''
private theorem refund{h} {{n A J : ℕ}} (hn : 2^48≤n) (hA : 1≤A)
    (square : (2:ℕ)^{4*h}≤((n+1)^2-1)^4) (enough : {j}≤J) :
    ({F}:ℝ)*{Y}*halfTableVolume n {Z} ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary {Z}),halfTent n A m*refund (J:ℝ) {Y} m := by
  apply shortPair_refund_read (h:={h}) (J₀:={j}) (rows:={row_count}) (cols:={cols}) hn hA
    (by decide) (by decide) (by decide) enough (by decide) square (by decide) (by decide) ?_ charge{h}
  intro i _ j _ _
  unfold offset QuarterRectangle.address gridBox endScore
  dsimp only
  omega

''')
    endpoints=[]
    for h,past,margin,use,F,S in path[1:]:
        endpoints.append(f'''theorem scaled{h}_endpoint :
    (((roughAt {h}*initialWord (4*{past}) {Y}/scale:ℕ):ℤ) -
      (({M}+{S}+markAt {h}:ℕ):ℤ)-((1:ℕ):ℤ)+(({F}:ℕ):ℤ)) =
       {margin} := by decide +kernel

''')
    base_end,last_end=first[1],last[1]
    close=f'''theorem verified_after{base_end}_height {{n h : ℕ}} (first : {base_end}≤h) (past : h<{last_end})
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
'''
    for i,(h,past,_,use,F,S) in enumerate(path[1:]):
        last_row=i+2==len(path)
        if not last_row:
            close+=f'  by_cases before{past} : h<{past}\n'
        left='first' if i==0 else f'(le_of_not_gt before{h})'
        right='past' if last_row else f'before{past}'
        close+=f'''  {'' if last_row else '· '}refine verified_scaled_cell (first:={h}) (past:={past}) (S:={S}) (F:={F})
      (by decide) {left} {right} (by decide) lo hi (by decide +kernel) ?_
      (show (0:ℤ)<_ by rw [scaled{h}_endpoint]; decide)
'''
        indent='  ' if last_row else '    '
        ref='refund_read' if use==H else f'refund{use}'
        close+=f'''{indent}intro A large left raw
{indent}have rawAt := (Nat.pow_le_pow_right (by decide) (show {4*use}≤4*h by omega)).trans raw
{indent}exact {ref} large left rawAt (by omega)
'''
    close+=f'''\ntheorem verified_through{last_end} {{n : ℕ}} (lo : 2^{H}≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^{last_end}) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^{base_end}
  · exact verified lo earlier
  exact of_binary_height_cells (fun _ => verified_after{base_end}_height) (le_of_not_gt earlier) hi

#print axioms runSpatialAt_sound
'''
    for h,*_ in path[1:]:
        close+=f'#print axioms scaled{h}_endpoint\n'
    close+=f'''#print axioms verified_through{last_end}

end OppermannP2.D9Terminal.H{artifact}
'''
    emit_module(f'D9CoarseScaled{artifact}', preamble+''.join(refunds)+''.join(endpoints)+cell+close)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('height', type=int)
    parser.add_argument('--check', action='store_true', help='compare without rewriting any generated input')
    parser.add_argument('--packed-sequential-out', type=Path, help='write an alternate packed proof to this separate path')
    args = parser.parse_args()
    generate(args.height, args.check, args.packed_sequential_out)
