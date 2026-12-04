#!/usr/bin/env python3
"""Recompute a trim-400 row ledger from archived affine quote witnesses."""

import argparse
from fractions import Fraction
from itertools import islice
from pathlib import Path
from struct import Struct, iter_unpack

from gen_joint_implicit_centered import centered_term, rounded_up
from gen_quadratic_rebate800_wide_head import columns
from scout_quadratic_affine_paths import NATIVE_INPUTS, ORDINARY


WITNESS = Struct('<HHqq')
HARD_TOP = 34047
SCORE_FIRST = 1600
SCORE_MIDDLE = 2816
SCORE_CENTERED = 3200
REUSE_THROUGH = 2048


def witnesses(bank, start, count):
    end = start + count*WITNESS.size
    return list(WITNESS.iter_unpack(bank[start:end])), end


def quote(record, levels, score, address, width, hi):
    stage, offset, hard, mark = record
    if (levels[stage] > score or 2*levels[stage] > hi+400 or address+offset > HARD_TOP):
        raise ValueError(f'ineligible stage {stage} or address {address+offset} at score {score}')
    return rounded_up(max(0,mark+(width+offset)*hard),hi-400)


def raw_offer(record, width):
    _, offset, hard, mark = record
    return max(0,mark+(width+offset)*hard)


def common_tail(tail_banks, guide=16):
    selected = {}
    for start, records in tail_banks.values():
        for address, record in enumerate(records,start):
            old = selected.get(address)
            if old is None or raw_offer(record,guide) < raw_offer(old,guide):
                selected[address] = record
    start, stop = min(selected),max(selected)+1
    tape = [selected[address] for address in range(start,stop)]
    differing = 0
    for width,(lo,records) in tail_banks.items():
        for address,record in enumerate(records,lo):
            revised = raw_offer(tape[address-start],width)
            if revised < raw_offer(record,width):
                raise ValueError('a common tail quote beat the supposedly exhaustive width search')
            differing += revised != raw_offer(record,width)
    return start, tape, differing


def marked_cost(fees, masses, denominator):
    total = 0
    scale = 2**70
    low_count = SCORE_MIDDLE-SCORE_FIRST
    middle_end = SCORE_CENTERED-SCORE_FIRST
    for fee, mass in zip(fees[:low_count],masses[:low_count],strict=True):
        total += rounded_up(fee*mass,scale)
    for i, mass in zip(range(low_count,middle_end,4),masses[low_count:],strict=True):
        total += rounded_up(max(fees[i:i+4])*mass,scale)
    for i in range(middle_end,len(fees)):
        k = SCORE_FIRST+i
        fee = fees[i]
        following = fees[i+1] if i+1 < len(fees) else 0
        increase = max(0,following-fee)
        total += centered_term(k,fee,following)
        if k+1 >= 5120 and increase:
            total += rounded_up(increase,denominator)-rounded_up(increase,12001)
    return total


def archived_prefix(lo, hi, archive_columns):
    fees, indices = [], []
    for k, points in archive_columns:
        origin = 33537-lo+k
        raw, index = min((max(0,mark+(hi-lo+address-origin)*hard),j)
                         for j,(address,hard,mark) in enumerate(points)
                         if origin <= address <= HARD_TOP)
        fees.append(rounded_up(raw,hi-400))
        indices.append(index)
    return fees, indices


def prefix_cost(fees, masses, count, denominator):
    low_count = min(count,SCORE_MIDDLE-SCORE_FIRST)
    if count <= SCORE_CENTERED-SCORE_FIRST:
        total = sum(rounded_up(fee*mass,2**70) for fee,mass in zip(fees[:low_count],masses[:low_count],strict=True))
        for i in range(low_count,count,4):
            mass = masses[low_count+(i-low_count)//4]
            total += rounded_up(max(fees[i:i+4])*mass,2**70)
        return total
    # The unchanged extra score keeps the last varied centered term's seam.
    return marked_cost(fees[:count+1],masses,denominator)


def check(directory, rows, square_mass, denominator, fee_output=None, prefix_output=None,
          reuse_through=REUSE_THROUGH, common_output=None):
    count, = Struct('<I').unpack((directory/'stage-levels.bin').read_bytes()[:4])
    levels = [level for level, in iter_unpack('<H',(directory/'stage-levels.bin').read_bytes()[4:])]
    if count != len(levels) or levels[0] != 0 or any(a >= b for a,b in zip(levels,levels[1:])):
        raise ValueError('invalid stage levels')
    tails = (directory/'tail-witnesses.bin').read_bytes()
    width_count, = Struct('<I').unpack_from(tails,0)
    tail_banks, pos = {}, 4
    for _ in range(width_count):
        width, lo, hi = Struct('<HHH').unpack_from(tails,pos)
        if width in tail_banks or not lo < hi <= HARD_TOP+1:
            raise ValueError('invalid tail addresses')
        records, pos = witnesses(tails,pos+6,hi-lo)
        tail_banks[width] = (lo,records)
    if pos != len(tails):
        raise ValueError('unexpected trailing tail records')
    if common_output is not None:
        common_start, common, differing = common_tail(tail_banks)
        combined = []
    masses = [int.from_bytes(mass,'little') for mass, in iter_unpack(
        '16s',(ORDINARY.parent.parent/'head-chords/bank-masses.bin').read_bytes())]
    hard_bank = (NATIVE_INPUTS/'lean-hard.bin').read_bytes()
    head = (directory/'head-witnesses.bin').read_bytes()
    row_count, start, split = Struct('<IHH').unpack_from(head,0)
    if row_count != len(rows) or start != SCORE_FIRST or split != max(8193,levels[-1]):
        raise ValueError('inconsistent witness geometry')
    pos = 8
    fee_tape = bytearray()
    if prefix_output is not None:
        archive_columns = list(islice(columns((ORDINARY/'affine-head-bands.bin').read_bytes()),
                                      reuse_through-SCORE_FIRST+1))
        if len(archive_columns) != reuse_through-SCORE_FIRST+1 or reuse_through >= split-1:
            raise ValueError('archived prefix lacks a complete pricing seam')
        reused, indices = [], []
        already_fit = 0
    for entry in rows:
        lo,hi = Struct('<HH').unpack_from(head,pos)
        y, width = hi-400, hi-lo
        head_records, pos = witnesses(head,pos+4,split-start)
        if len(head_records) != split-start:
            raise ValueError('incomplete head records')
        origin = 33537-lo
        tail_start, tail = tail_banks[width]
        first = origin+split-tail_start
        tail_records = tail[first:first+y-split]
        if first < 0 or len(tail_records) != y-split:
            raise ValueError('incomplete tail records')
        fees = [quote(r,levels,k,origin+k,width,hi)
                for k,r in enumerate((*head_records,*tail_records),start)]
        gross_word, = Struct('<q').unpack_from(hard_bank,8*(HARD_TOP+1+33536-lo))
        gross = (3*y-2*hi)*gross_word//y
        square = rounded_up(2**44*square_mass.numerator,square_mass.denominator*y)+1
        marked = marked_cost(fees,masses,denominator)
        actual = (lo,hi,gross,square,marked,gross-square-marked)
        if actual != entry:
            raise ValueError(f'witnesses disagree with {entry}: got {actual}')
        increase = 0
        if prefix_output is not None:
            prior, endpoints = archived_prefix(lo,hi,archive_columns)
            original = fees[:len(prior)]
            old_cost = prefix_cost(fees,masses,len(prior),denominator)
            new_cost = prefix_cost(prior+fees[len(prior):],masses,len(prior),denominator)
            increase = new_cost-old_cost
            max_fee = max(a-b for a,b in zip(prior,original,strict=True))
            already_fit += sum(a <= b for a,b in zip(prior,original,strict=True))
            reused.append((lo,hi,old_cost,new_cost,increase,max_fee,actual[-1]-increase))
            indices.extend(endpoints)
            fees[:len(prior)] = prior
        if common_output is not None:
            tail_increase = 0
            if differing:
                common_offset = origin+split-common_start
                selected = common[common_offset:common_offset+y-split]
                if common_offset < 0 or len(selected) != y-split:
                    raise ValueError('incomplete common tail records')
                fees[split-start:] = [quote(r,levels,k,origin+k,width,hi)
                                     for k,r in enumerate(selected,split)]
                tail_increase = marked_cost(fees,masses,denominator)-marked-increase
            debit = marked+increase+tail_increase
            combined.append((lo,hi,gross,square,debit,gross-square-debit))
        if fee_output is not None:
            fee_tape.extend(Struct(f'<{len(fees)}Q').pack(*fees))
    if pos != len(head):
        raise ValueError('unexpected trailing head records')
    verified = (prefix_output is None or all(r[-1] > 0 for r in reused)) and (
        common_output is None or all(r[-1] > 0 for r in combined))
    if fee_output is not None and verified:
        fee_output.parent.mkdir(parents=True,exist_ok=True)
        fee_output.write_bytes(fee_tape)
    if prefix_output is not None:
        prefix_output.mkdir(parents=True,exist_ok=True)
        (prefix_output/'prefix-reuse.tsv').write_text(''.join('\t'.join(map(str,r))+'\n' for r in reused))
        (prefix_output/'prefix-indices.bin').write_bytes(Struct(f'<{len(indices)}H').pack(*indices))
        print(f'{already_fit}/{len(indices)} archive fees already fit, maximum fee increase {max(r[-2] for r in reused)}, '
              f'maximum debit increase {max(r[-3] for r in reused)}, margin {min(r[-1] for r in reused)}')
    if common_output is not None:
        span = Struct('<HH').pack(common_start,common_start+len(common))
        common_output.write_bytes(span+b''.join(WITNESS.pack(*r) for r in common))
        common_output.with_suffix('.tsv').write_text(''.join('\t'.join(map(str,r))+'\n' for r in combined))
        print(f'{len(common)} common tail witnesses, {differing} changed raw width-address prices, '
              f'combined margin {min(r[-1] for r in combined)}')
    weakest = min(rows,key=lambda row: row[-1])
    print(f'{len(rows)} rows, {len(levels)-1} stages, {width_count} shared tail widths, minimum {weakest}')
    return verified


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('ledger',type=Path)
    parser.add_argument('--square-mass',type=Fraction,default=Fraction(192,10000))
    parser.add_argument('--denominator',type=int,default=44000,choices=(12001,32000,44000))
    parser.add_argument('--fees',type=Path,help='write checked rows as contiguous little-endian unsigned words')
    parser.add_argument('--archived-prefix',type=Path,help='replace initial scores by old checked endpoint quotes')
    parser.add_argument('--reuse-through',type=int,default=REUSE_THROUGH)
    parser.add_argument('--common-tail',type=Path,help='reprice and export one width-independent tail route')
    args = parser.parse_args()
    if not SCORE_FIRST <= args.reuse_through <= 8192:
        parser.error('the checked head archive spans scores 1600–8192')
    verified = check(args.directory,[tuple(map(int,line.split())) for line in args.ledger.read_text().splitlines()],
                     args.square_mass,args.denominator,args.fees,args.archived_prefix,args.reuse_through,
                     args.common_tail)
    raise SystemExit(not verified)
