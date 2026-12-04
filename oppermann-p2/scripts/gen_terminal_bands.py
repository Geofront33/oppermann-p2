#!/usr/bin/env python3
"""Propose the exact integers and Lean source for bands using the terminal D9 readouts."""

import argparse
from dataclasses import dataclass
import mmap
from pathlib import Path
import re
import struct

from gen_terminal_cutoffs import aligned_checkpoint, emit_aligned


Q = 2**43
WIDTH = 28913
FIRST = 725
PROJECT = Path(__file__).resolve().parents[1]
LEAN = PROJECT / "OppermannP2"
ANALYTIC = LEAN / "Analytic"


def ceil(a, b):
    return (a+b-1)//b


def weighted(a, b, y):
    d = b-a
    log_floor = 69*a//1600
    mass = ceil(Q*d, a)-Q*d*d//(2*a*a)+ceil(Q*d**3, 3*a**3)+ceil(650*Q, log_floor**5)
    return min(ceil(ceil(Q*(4*y-a), 4*y)*mass, Q), mass-Q*d//(4*y))


def prime_mass_prefix(first=None):
    first = FIRST if first is None else first
    values = [0]*(WIDTH//4+1)
    for a in range(first, len(values)-1):
        lower = Q//a-ceil(Q,2*a*a)-ceil(650*Q,(69*a//400)**5)
        values[a+1] = values[a]+max(0, lower)
    return values


@dataclass(frozen=True)
class Band:
    start: int
    end: int
    z: int
    y: int
    step: int
    bank_high: int

    @property
    def bank_low(self):
        return self.z//8*8

    @property
    def rows(self):
        return (self.bank_high-self.bank_low)//8

    @staticmethod
    def address(h):
        return 2*(14432-4*h)+16

    @property
    def cols(self):
        v = self.bank_low+8
        minimum = min((WIDTH-1-self.address(self.start))//4, self.score-self.y)
        return (minimum-2*v)//self.step+1

    @property
    def score(self):
        return 4*(self.start+1)

    @property
    def split(self):
        return (self.y+3)//4-21

    @property
    def first_bit(self):
        return self.z//4

    @property
    def end_bit(self):
        return (self.y-1)//4+1

    def harmonic(self, a8, levels):
        data = (a8/f"{self.z}.bin").read_bytes()
        words = struct.unpack_from("<28252Q", data, 28252*8)
        record = (levels/f"terminal-{self.start}.levels").read_bytes()
        levels = struct.unpack(f"<{self.split-self.first_bit}H", record)
        gross = [
            ceil(weighted(max(4*self.z,16*i),min(4*self.y,16*(i+1)),self.y)
                 *(Q+ceil(words[level],32)),Q)
            for i,level in enumerate(levels,self.first_bit)
        ]
        return [sum(gross[i:i+32]) for i in range(0,len(gross),32)]

    def refunds(self, d3, prefix, first=None):
        first = FIRST if first is None else first
        result = []
        offset = self.address(self.start)
        ratio = 27**4
        for i in range(1,self.rows+1):
            v = self.bank_low+8*i
            a = max(self.z,v-8)
            left = prefix[v]-prefix[a]
            row = (2*(v-first)+1)*WIDTH
            amount = 0
            for j in range(self.cols):
                b = a if j==0 else v+self.step*(j-1)
                w = v+self.step*j
                addr = offset+4*(w+v)
                gap = self.score-self.y-v-w
                if addr>=WIDTH or gap<=0:
                    continue
                lower = max(0,Q-d3[row+addr])
                second = max(0,left-1) if j==0 else prefix[w]-prefix[b]
                divisor = Q**2*v*(ratio+11)*self.y*(2 if j==0 else 1)
                amount += left*second*lower*self.z*ratio*gap//divisor
            result.append(amount)
        return result


def substitute_integers(source, params):
    pattern = re.compile(r"(?<!\d)(?:"+"|".join(map(str,params))+r")(?!\d)")
    return pattern.sub(lambda m: str(params[int(m.group())]),source)


def replace_proof_block(source, first, last, replacement):
    i = source.index(first)
    j = source.index(last,i)
    return source[:i]+replacement.rstrip()+"\n\n"+source[j:]


def emit_numbers(band, groups, common, charge=None):
    path = ANALYTIC / "D9TerminalNumbers1860.lean"
    source = path.read_text()
    read_low = (band.address(band.end-1)+3)//4
    params = common | {3450:read_low,7040:read_low+4*band.split+1, 918:band.end_bit}
    source = substitute_integers(source,params)
    source = source.replace(
        f"OppermannP2.Analytic.D9TerminalSpatialInput{band.start}",
        f"TerminalSpatialReplay.D9TerminalSpatialInput{band.start}",
    )
    chunks = []
    for j,value in enumerate(groups):
        start = band.first_bit+32*j
        count = min(32,band.split-start)
        end = start+count
        chunks.append(
            f"private theorem part{j} : harmonicGroup {start} {count}={value} := by decide +kernel"
        )
        signature = f"private theorem harmonicPrefix{j} : (∑ i∈Ico {band.first_bit} {end}, harmonic i)={sum(groups[:j+1])} :=\n"
        if j == 0:
            proof = f"  (harmonicGroup_eq {start} {count}).trans part{j}"
        else:
            proof = f"  append_harmonic {start} {count} harmonicPrefix{j-1} (by decide) part{j}"
        chunks.append(signature+proof)
    chunks.append(
        f"theorem harmonic_exact : (∑ i∈Ico {band.first_bit} {band.split},harmonic i)={sum(groups)} :=\n"
        f"  harmonicPrefix{len(groups)-1}"
    )
    source = replace_proof_block(source,"private theorem part0","def spatialLimit","\n\n".join(chunks))
    if charge is not None:
        source = replace_proof_block(source,"def spatialLimit","theorem positive_height",
                                     f"def spatialLimit (h : ℕ) : ℕ := {charge}")
    return source


def emit_pairs(band, refunds, common):
    source = (ANALYTIC/"D9TerminalPairs1860.lean").read_text()
    name = f"TerminalAlignedH{band.start}"
    tail_start = (band.address(band.start)+3)//4+2*(band.bank_low+8)
    params = common | {744:band.bank_low,25:band.rows,26:band.rows+1,32:band.step,120:band.cols,5000:tail_start}
    source = substitute_integers(source,params).replace("TerminalAligned944",name)
    tails = ",\n  ".join(
        f"packedLowerTail% {aligned_checkpoint(q)[1]}, {tail_start}"
        for q in range(band.bank_low,band.bank_high+1,8)
    )
    head = f"private def lowerTails : Fin {band.rows+1} → ℕ := ![\n  {tails}]"
    source = replace_proof_block(source,"private def lowerTails","private theorem tails_checked",head)
    checks = "\n".join(
        f"private theorem checked{i} : rowCredit {i}={value} := by decide +kernel"
        for i,value in enumerate(refunds)
    )
    words = ", ".join(map(str,refunds))
    proofs = "\n".join(f"  · exact checked{i}" for i in range(len(refunds)))
    chunk = f"""{checks}

private def rowQuotes : Fin {band.rows} → ℕ := ![{words}]

private theorem row_eq (i : Fin {band.rows}) : rowCredit i.val=rowQuotes i := by
  fin_cases i
{proofs}"""
    return replace_proof_block(source,"private theorem checked0","private def rowQuote (",chunk)


def emit_band(band, d3, prefix, a8, levels, first, spatial):
    groups = band.harmonic(a8,levels)
    refunds = band.refunds(d3,prefix,first)
    if not 0<band.cols or not 0<band.rows:
        raise ValueError(f"empty refund grid at {band.start}")
    replaces = {
        1860:band.start,1883:band.end,751:band.z,3672:band.y,187:band.first_bit,897:band.split,
        1872:band.start+12,7440:4*band.start,7444:band.score,130440308840:sum(refunds),
        8415559599086:sum(groups),
    }
    name = f"TerminalAlignedH{band.start}"
    (LEAN/"HalfTableHighD3Stages"/f"{name}.lean").write_text(emit_aligned(band.bank_low,band.bank_high,name))
    helper = substitute_integers((ANALYTIC/"D9TerminalSpatialBudget1860.lean").read_text(),replaces)
    helper = helper.replace(
        f"OppermannP2.Analytic.D9TerminalSpatialData{band.start}",
        f"TerminalSpatialReplay.D9TerminalSpatialData{band.start}",
    )
    wrapper = substitute_integers((ANALYTIC/"D9TerminalVerified1860.lean").read_text(),replaces)
    charge = None
    if spatial is not None:
        count,total = spatial
        def charge_at(h):
            return f"BrunBudget.productWord (heightWord ({h}-{band.start})) {total}+{count}"
        charge = charge_at("h")
        theorem = f"""theorem spatialAt_total (H : ℕ) :
    ∑ i∈Ico {band.first_bit} {band.split}, spatialAt H i ≤ {charge_at("H")} := by
  have bound := certificate.sum_wordAt H
  rw [bits_eq,Nat.card_Ico] at bound
  exact bound

#print axioms spatialAt_total
"""
        helper = replace_proof_block(helper,"theorem spatialAt_total_early","#print axioms rectangle_word",theorem)
        helper = re.sub(r"^#print axioms spatialAt_total_(early|late)\n","",helper,flags=re.M)
        wrapper = replace_proof_block(wrapper,"  · by_cases early :","theorem verified {",
                                      "  · exact spatialAt_total h")
    (ANALYTIC/f"D9TerminalSpatialBudget{band.start}.lean").write_text(helper)
    (ANALYTIC/f"D9TerminalNumbers{band.start}.lean").write_text(emit_numbers(band,groups,replaces,charge))
    (ANALYTIC/f"D9TerminalPairs{band.start}.lean").write_text(emit_pairs(band,refunds,replaces))
    (ANALYTIC/f"D9TerminalVerified{band.start}.lean").write_text(wrapper)
    print(f"{band.start} {band.end} {band.z} {band.y} {sum(groups)} {sum(refunds)}",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchors", required=True, type=Path)
    parser.add_argument("--d3-lanes", required=True, type=Path)
    parser.add_argument("--first-cofactor-cutoff", default=FIRST, type=int)
    parser.add_argument("--a8", required=True, type=Path)
    parser.add_argument("--levels", default=PROJECT/"data", type=Path)
    parser.add_argument("--spatial-checked", type=Path)
    parser.add_argument("start", type=int, nargs="+")
    args = parser.parse_args()
    anchors = {}
    for line in args.anchors.read_text().splitlines():
        start,end,z,y,_,step,top = map(int,line.split())
        anchors[start] = Band(start,min(end,3589),z,y,step,ceil(top,8)*8)
    spatial = {}
    if args.spatial_checked:
        for line in args.spatial_checked.read_text().splitlines():
            start,_,z,y,n,total = map(int,line.split())
            spatial[start] = z,y,n,total
    first = args.first_cofactor_cutoff
    with args.d3_lanes.open("rb") as source, mmap.mmap(source.fileno(),0,access=mmap.ACCESS_READ) as mm:
        with memoryview(mm).cast("Q") as d3:
            count, partial = divmod(len(d3),2*WIDTH)
            if partial or not 160<=first<=1560 or first+count-1>1560:
                raise ValueError("unexpected width for the integrated D3 lanes")
            prefix = prime_mass_prefix(first)
            for start in args.start:
                if start in (1837,1860) or start not in anchors:
                    parser.error("provide an anchor other than the manually checked pilots 1837 and 1860")
                band = anchors[start]
                if not first<=band.z<band.bank_high<first+count:
                    parser.error(f"the cofactor lanes do not cover anchor {start}")
                budget = None
                if args.spatial_checked:
                    record = spatial.get(start)
                    if record is None or record[:3] != (band.z,band.y,band.split-band.first_bit):
                        parser.error(f"missing matching spatial certificate at {start}")
                    budget = record[2:]
                emit_band(band,d3,prefix,args.a8,args.levels,first,budget)


if __name__ == "__main__":
    main()
