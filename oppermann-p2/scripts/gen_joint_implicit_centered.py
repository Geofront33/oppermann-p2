#!/usr/bin/env python3
"""Generate kernel-checkable proposals for centered rough-15 rows."""

import argparse
from pathlib import Path

from check_joint_implicit_band import ROOT, SOURCE, rounded_up, row_data
from check_joint_refined_family import put


REFERENCE_START = 26412
REFERENCE_HEIGHT = 26040
TAIL_ADDRESS = 11000
BATCH_SIZE = 4


def centered_term(k, fee, after):
    ticks = 50_000_000 if k+1 < 3584 else min(
        66_000_000, 21_100_000 + rounded_up(
            4*69315*(k+1)*10**12, 1_280_000_000 << ((k+1)//256)))
    return (rounded_up(fee*(6*k*k-3*k+2), 6*k**3)
            + rounded_up(max(0, fee-after)*ticks, 10**12)
            + rounded_up(max(0, after-fee), 12001))


def centered_chunks(prices, first):
    stop = first + len(prices)
    sums = []
    for left in range(3200, stop, 128):
        value = 0
        for k in range(left, min(left + 128, stop)):
            fee = prices[k-first]
            after = prices[k+1-first] if k+1 < stop else 0
            value += centered_term(k, fee, after)
        sums.append(value)
    return sums


def generator(mass_low, mass_middle):
    scale = 2**70

    def charges(_archive, lo, hi, rough, prices):
        height = hi-376
        low = sum(rounded_up(prices[k-1920]*mass_low[k-1664], scale) for k in range(1920, 2816))
        middle = sum(rounded_up(max(prices[k-1920:k-1916])*mass_middle[(k-2816)//4], scale)
                     for k in range(2816, 3200, 4))
        high = sum(centered_chunks(prices, 1920))
        marked = low+middle+high
        q = 1 << 43
        exponent = min(50, max(0, (lo-1)//128 - (2*hi+383)//384))
        squares = rounded_up(2*q*(1920-752+256), 5*(1<<15)*height) + rounded_up(4*q, 1<<exponent)
        gross = rough*(3*height-2*hi)//height
        return low,middle,high,marked,gross-marked-squares
    return charges


def number_source(lo, hi, rough, low, middle, high, mark, margin):
    height = hi-376
    count = height-1920
    name = f"CenteredRow{lo}"
    return f'''import OppermannP2.HalfJointImplicitBandCentered
import OppermannP2.HalfTerminalCenteredReplay
import OppermannP2.HalfTerminalBankReplay

namespace OppermannP2.HalfJoint.ImplicitJoint.{name}

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)
open HalfTerminalFive (centeredDebitFrom)
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨{lo},by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨{hi},by decide,by decide,by decide⟩
def picked : ℕ → ℕ := refinedPicks% "joint-centered-{lo}-stages.bin"
def words : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-{lo}-fees.bin", {count}
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)={low} := by
  rw [lowWord_eq_bank]
  decide +kernel
private theorem middle_checked : middleWord price={middle} := by decide +kernel
private theorem high_checked : centeredSuffix {height-3200} price={high} :=
  centeredSuffixReplay% {lo}, {height-3200}, price, "data/joint-centered-{lo}-chunks.txt"
theorem debit : centeredDebitFrom 1920 physical.height price={mark} := by
  unfold centeredDebitFrom
  change lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix {height-3200} price={mark}
  rw [low_checked,middle_checked,high_checked]

theorem rough_checked : digit roughWord.b geometry.offset={rough} := by decide +kernel
theorem margin : grossWord {rough} {hi} {height} - ({mark}+squareWords {lo} {hi} 15 {height} Grid.Q)={margin} ∧
    {mark}+squareWords {lo} {hi} 15 {height} Grid.Q<grossWord {rough} {hi} {height} := by decide +kernel

end OppermannP2.HalfJoint.ImplicitJoint.{name}
'''


def proof_source(lo, hi, cap):
    height = hi-376
    name = f"CenteredRow{lo}"
    previous = lo-4
    if lo == 26416:
        old_module = f"HalfJointImplicitBandRow{previous}"
        old = f"CheckedBand.Row{previous}"
    else:
        old_module = f"HalfJointImplicitCenteredRow{previous}"
        old = f"CenteredRow{previous}"
    trace = f"Prefix{cap}.traceThrough{cap}"
    return f'''import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.{old_module}
import OppermannP2.HalfJointImplicitCenteredData{lo}
import OppermannP2.HalfJointImplicitReplayThrough{cap}

namespace OppermannP2.HalfJoint.ImplicitJoint.{name}

open LegendreP2 FiniteSieve Joint.Packed Band
open private OppermannP2.HalfJoint.ImplicitJoint.{old}.checked from OppermannP2.{old_module}

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

private theorem checked : Band.check physical {trace}.state {cap} picked price
    480 {(height+3)//4-480}=true :=
  Band.Translate.check_of_translate (old:={old}.physical) (lanes:=1) ⟨by decide,by decide⟩
    {old}.checked
    (implicitTranslatedBandQuotes% {old}.geometry, geometry, {old}.physical, physical,
      {trace}.state, {cap}, 1, {old}.picked, {old}.price, picked, price,
      480, {(height+3)//4-480})

theorem certified {{n : ℕ}} (row : InFiniteScore {lo} {hi} n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge (states:={trace}.state)
    (picked:=picked) (price:=price) row (by decide)
    Prefix{cap}.trace_started ?_ rough_checked (le_of_eq debit) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using {trace}.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.{name}
'''


def shared_data_source(lo, hi, cut, prefix_count, low, middle, high, marks):
    height = hi - 376
    blocks = (height - 3200) // 4
    shift = (lo - REFERENCE_START) // 4
    return f'''
namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow{lo}

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-{lo}-head-fees.bin", {prefix_count}
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-{lo}-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee {shift} {cut} {REFERENCE_HEIGHT} {height} headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)={low} := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price={middle} := by decide +kernel

private theorem high_checked : centeredQuartetPart {blocks} price4 0 {blocks}={high} :=
  centeredQuartetReplay% {blocks}, price4, "data/joint-centered-{lo}-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix {height-3200} price={marks} := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix {height-3200} price={high} :=
    (centeredSuffix_eq_quartets {blocks} price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow{lo}
'''


def shared_proof_source(lo, hi, cap, cut, rough, marks, margin, rebate=None):
    height = hi - 376
    shift = (lo - REFERENCE_START) // 4
    reference = f"CheckedBand.Row{REFERENCE_START}"
    trace = f"Prefix{cap}.traceThrough{cap}"
    total = marks
    rebate_lines = unit_argument = unit_proof = ""
    certifier = "holdsAt_of_centered_check"
    read_debit = "(le_of_eq debit_checked)"
    if rebate is not None:
        units, total, saved = rebate
        unit_argument = f" (units:={units})"
        unit_proof = " (by decide)"
        certifier = "holdsAt_of_rebated_centered_check"
        read_debit = "rebated_debit"
        rebate_lines = f'''

private theorem rebate_checked : {units}*price 4095/10000000={saved} := by decide +kernel

private theorem rebated_debit :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price ≤ {marks}+{units}*price 4095/10000000 := by
  rw [debit_checked,rebate_checked]'''
    return f'''
namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow{lo}

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨{lo},by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨{hi},by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick {shift} {cut} headPick {reference}.picked

private theorem rough_checked : digit roughWord.b geometry.offset={rough} := by decide +kernel

private theorem margin : grossWord {rough} {hi} {height} -
      ({marks}+squareWords {lo} {hi} 15 {height} Grid.Q)={margin} ∧
    {marks}+squareWords {lo} {hi} 15 {height} Grid.Q<grossWord {rough} {hi} {height} := by decide +kernel

private theorem head_checked : Band.check physical {trace}.state {cap} headPick
    (fun k => headFee (k/4)) 480 {cut-480}=true :=
  implicitBandQuotes% geometry, physical, {trace}.state, {cap},
    headPick, (fun k => headFee (k/4)), 480, {cut-480}

private theorem checked : Band.check physical {trace}.state {cap} picked price
    480 {height//4-480}=true :=
  check_of_shared_tail (old:={reference}.physical) (next:=physical)
    (states:={trace}.state) (cap:={cap}) (oldFee:=CenteredReference.price)
    (lanes:={shift}) (cut:={cut}) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = {total} :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:={height-3200}) (fees:=price) (marked:={total}) (by decide) debit{rebate_lines}

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {{n : ℕ}} (bandScore : InFiniteScore {lo} {hi} n) : HoldsAt n := by
  refine {certifier} physical verified_joint_mass_edge
    (n:=n) (cap:={cap}) (roughCost:={rough}) (marks:={marks}){unit_argument} (states:={trace}.state)
    (picked:=picked) (price:=price) bandScore (by decide){unit_proof}
    Prefix{cap}.trace_started ?_ rough_checked {read_debit} ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using {trace}.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow{lo}
'''


def shared_join(start, rows, previous):
    end = rows[-1][1]
    lines = ["", "namespace OppermannP2.HalfJoint.ImplicitJoint", "",
             f"theorem centered_{start}_through_{end} {{n : ℕ}}",
             f"    (bandScore : InFiniteScore {start} {end} n) : HoldsAt n := by"]
    lower = "bandScore.1"
    if previous is not None:
        at = rows[0][0]
        lines.extend([f"  by_cases before{at} : (n+1)^128 ≤ 2^{at}",
                      f"  · exact centered_{start}_through_{at} ⟨{lower},before{at}⟩"])
        lower = f"(lt_of_not_ge before{at}).le"
    for lo, hi in rows[:-1]:
        lines.extend([f"  by_cases before{hi} : (n+1)^128 ≤ 2^{hi}",
                      f"  · exact CenteredRow{lo}.certified ⟨{lower},before{hi}⟩"])
        lower = f"(lt_of_not_ge before{hi}).le"
    lo, _ = rows[-1]
    lines.extend([f"  exact CenteredRow{lo}.certified ⟨{lower},bandScore.2⟩", "",
                  f"#print axioms centered_{start}_through_{end}", "",
                  "end OppermannP2.HalfJoint.ImplicitJoint", ""])
    return "\n".join(lines)


def rebate_units(low):
    return 211 if low < 26596 else 222


def integer_rebate(low, prices):
    return rebate_units(low)*prices[4095-1920]//10000000


def generate_shared(archive, start, stop, cap, cost, rebated=False):
    first, last = (26584, 26600) if rebated else (26416, 26584)
    if cap != 1040 or not first <= start < stop <= last:
        raise ValueError(f"shared rows require the checked 1040-stage range from {first} to {last}")

    def archive_cost(path, lo, hi, rough, prices):
        low,middle,high,marks,margin = cost(path,lo,hi,rough,prices)
        return low,middle,high,marks,margin+(integer_rebate(lo, prices) if rebated else 0)

    path = ROOT / "data" / f"joint-implicit15-{REFERENCE_START}-fees.bin"
    raw = path.read_bytes()
    if len(raw) != 5*(REFERENCE_HEIGHT-1920):
        raise ValueError("reference fee count disagrees with the checked row")
    reference = [int.from_bytes(raw[i:i+5], "little") for i in range(0, len(raw), 5)]
    lo = start
    previous = None
    while lo < stop:
        first = lo
        data_parts = ["import OppermannP2.HalfJointImplicitCenteredArithmetic",
                      "import OppermannP2.HalfJointImplicitCenteredReference",
                      "import OppermannP2.HalfJointImplicitCenteredSharedTail",
                      "import OppermannP2.HalfTerminalBankReplay", "",
                      "set_option Elab.async false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
        proof_parts = [f"import OppermannP2.HalfJointImplicitCenteredData{first}",
                       "import OppermannP2.HalfJointImplicitCenteredReferenceChecked",
                       "import OppermannP2.HalfJointImplicitCenteredConclusion"]
        if rebated:
            proof_parts.append("import OppermannP2.HalfJointImplicitCenteredRebate")
        if previous is not None:
            proof_parts.append(f"import OppermannP2.HalfJointImplicitCenteredRow{previous}")
        proof_parts.extend(["", "set_option Elab.async false", "set_option maxRecDepth 100000",
                            "set_option maxHeartbeats 500000", "set_option exponentiation.threshold 100000"])
        rows = []
        for _ in range(BATCH_SIZE):
            if lo >= stop:
                break
            lo,hi,rough,*_,stages,prices = row_data(archive,lo,cap,archive_cost)
            if hi != lo+4 or hi > stop:
                raise ValueError("the shared reference requires complete four-score rows")
            height = hi-376
            shift = lo-REFERENCE_START
            cut = (TAIL_ADDRESS-(30128-lo)-4)//4
            front = 4*cut-1920
            head = prices[:front:4]
            prices = prices[:front]+[rounded_up(value*REFERENCE_HEIGHT,height) for value in reference[front-shift:]]
            if len(prices) != height-1920:
                raise ValueError("translated reference does not exactly fill the tail")
            low,middle,high,marks,margin = cost(archive,lo,hi,rough,prices)
            saved = integer_rebate(lo, prices) if rebated else 0
            if saved > marks:
                raise ValueError("rebate exceeds the unrebated marked debit")
            margin += saved
            if margin <= 0:
                raise ValueError(f"nonpositive shared price margin at {lo}: {margin}")
            stem = ROOT / "data" / f"joint-centered-{lo}"
            put(stem.with_name(stem.name+"-head-fees.bin"), b"".join(x.to_bytes(5,"little") for x in head))
            put(stem.with_name(stem.name+"-head-stages.bin"),
                b"".join(x.to_bytes(2,"little") for item in stages if item[0]<4*cut for x in item))
            put(stem.with_name(stem.name+"-shared-chunks.txt"),
                "".join(f"{x}\n" for x in centered_chunks(prices,1920)).encode())
            data_parts.append(shared_data_source(lo,hi,cut,len(head),low,middle,high,marks))
            rebate = (rebate_units(lo),marks,saved) if rebated else None
            proof_parts.append(shared_proof_source(lo,hi,cap,cut,rough,marks-saved,margin,rebate))
            rows.append((lo,hi))
            rebate_note = f", rebate {saved}" if rebated else ""
            print(f"{lo}–{hi} margin {margin}, {len(head)} direct quotes{rebate_note}", flush=True)
            lo = hi
        if rebated and len(rows) > 1:
            proof_parts.append(shared_join(start,rows[:-1],previous))
            proof_parts.append(shared_join(start,rows[-1:],first))
        else:
            proof_parts.append(shared_join(start,rows,previous))
        put(SOURCE / f"HalfJointImplicitCenteredData{first}.lean", "\n".join(data_parts).encode())
        put(SOURCE / f"HalfJointImplicitCenteredRow{first}.lean", "\n".join(proof_parts).encode())
        previous = first


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("masses", type=Path)
    parser.add_argument("--first", type=int, required=True)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--stage-cap", type=int, default=1040)
    parser.add_argument("--shared-tail", action="store_true", help="replay four-row batches with the checked reference tail")
    parser.add_argument("--rebated-extension", action="store_true", help="use the checked rebate on scores 26584–26600")
    args = parser.parse_args()
    if args.rebated_extension and not args.shared_tail:
        parser.error("--rebated-extension requires --shared-tail")
    def mass(bank):
        return [int(x) for x in (args.masses/f"oppermann-five-mass-{bank}.txt").read_text().split()]

    cost = generator(mass("low"),mass("medium"))
    if args.shared_tail:
        generate_shared(args.archive,args.first,args.through,args.stage_cap,cost,args.rebated_extension)
        return
    lo = args.first
    while lo<args.through:
        lo,hi,rough,low,middle,high,mark,margin,stages,prices = row_data(
            args.archive,lo,args.stage_cap,cost)
        stem = ROOT/"data"/f"joint-centered-{lo}"
        stem.with_name(stem.name+"-stages.bin").write_bytes(
            b"".join(x.to_bytes(2,"little") for row in stages for x in row))
        stem.with_name(stem.name+"-fees.bin").write_bytes(
            b"".join(x.to_bytes(5,"little") for x in prices))
        stem.with_name(stem.name+"-chunks.txt").write_text(
            "".join(f"{x}\n" for x in centered_chunks(prices,1920)))
        name = f"HalfJointImplicitCenteredRow{lo}"
        (SOURCE/f"HalfJointImplicitCenteredData{lo}.lean").write_text(
            number_source(lo,hi,rough,low,middle,high,mark,margin))
        (SOURCE/f"{name}.lean").write_text(proof_source(lo,hi,args.stage_cap))
        print(name, margin, flush=True)
        lo = hi
    if lo != args.through:
        parser.error("the requested endpoint is inside a row")


if __name__ == "__main__":
    main()
