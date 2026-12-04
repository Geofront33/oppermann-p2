#!/usr/bin/env python3
"""Export bridge quotes from the native replay for exact affine debit checks."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
from struct import iter_unpack, pack
import subprocess
import sys
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT))

from check_terminal_half import ARCHIVE
from check_terminal_quadratic import export_hard_columns
from check_joint_implicit_band import rounded_up
from gen_joint_implicit_centered import centered_term
from gen_five_observed_assembly import write_module


START = 1600
LOW_END = 2816
MID_END = 3200
COMMON_END = 9236
# Include the next fee after the replaced scores for the final centered variation.
HEAD_COUNT = COMMON_END - START + 2
ROW_START = 29504
ROW_COUNT = 327
ROW_WIDTH = 4
MOMENT_SCALE = 10**18

PATCHES = (
    "terminal-half.patch", "terminal-edge.patch", "terminal-residual.patch",
    "terminal-batch.patch", "terminal-prime-mass.patch", "terminal-quadratic.patch",
    "terminal-compressed-scout.patch", "terminal-packed-narrow-scout.patch",
    "terminal-packed-gap-scout.patch", "terminal-packed-gap-witness.patch",
)

QUOTE_MARK = "  for (auto &r : rows) {\n    for (i64 &fee : r.fee) {"
QUOTE_EXPORT = f"""  std::ofstream affineHead("affine-head-quotes.bin", std::ios::binary);
  for (const Row &row : rows) {{
    const size_t count = {HEAD_COUNT};
    if (row.fee.size() < count) throw std::logic_error("short affine quote row");
    affineHead.write(reinterpret_cast<const char*>(row.fee.data()), count*sizeof(i64));
  }}
  affineHead.close();
  if (!affineHead) throw std::runtime_error("could not write affine head quotes");
  std::ofstream affineHeadSample("common-head-1604.bin", std::ios::binary);
  for (const Row &row : rows) {{
    const i64 word = row.fee.at(1604-Z);
    affineHeadSample.write(reinterpret_cast<const char*>(&word), sizeof(i64));
  }}
  affineHeadSample.close();
  if (!affineHeadSample) throw std::runtime_error("could not write affine head sample");
"""

MASS_MARK = "  auto coarseFactors = bank;"
MASS_EXPORT = f"""  std::ofstream affineMass("affine-head-masses.bin", std::ios::binary);
  const auto writeMass = [&affineMass](i128 mass) {{
    if (mass < 0) throw std::logic_error("negative reciprocal mass");
    for (int byte = 0; byte < 16; ++byte)
      affineMass.put(static_cast<char>((mass >> (8*byte)) & 255));
  }};
  for (int k = {START}; k < {LOW_END}; ++k) writeMass(bank[k].total);
  for (int k = {LOW_END}; k < {MID_END}; k += 4) {{
    i128 mass = 0;
    for (int j = k; j < k+4; ++j) mass += coarse[j].total;
    writeMass(mass);
  }}
  affineMass.close();
  if (!affineMass) throw std::runtime_error("could not write affine head masses");
"""


def insert_export(source, marker, code):
    if source.count(marker) != 1:
        raise ValueError(f"native export insertion point changed: {marker!r}")
    return source.replace(marker, code + marker, 1)


def export(output, archive, hard_bank, widths, stop):
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="quadratic-affine-native-") as tmp:
        work = Path(tmp)
        subprocess.run(["tar", "-xf", archive, "-C", work, "numerical-verification/finite"], check=True)
        source = work / "numerical-verification/finite"
        patches = PATCHES[:-1] if widths or stop is not None else PATCHES
        for name in patches:
            with (PROJECT / name).open("rb") as patch:
                subprocess.run(["patch", "-s", "-f", "-F", "0"], stdin=patch, cwd=source, check=True)
        terminal = source / "terminal.cpp"
        code = insert_export(terminal.read_text(), QUOTE_MARK, QUOTE_EXPORT)
        code = insert_export(code, MASS_MARK, MASS_EXPORT)
        if widths:
            old = "    const int b = a + (a < 1600 ? 1 : a < 2816 ? 2 : a < 3200 ? 4 : 2);"
            if code.count(old) != 1:
                raise ValueError("native group boundary changed")
            expression = "".join(f"a >= {first} ? {size} : " for first, size in reversed(widths)) + "2"
            code = code.replace(old, f"    const int implicitStep = {expression};\n"
                                "    const int b = std::min(bankEnd, a + "
                                "(a < 1600 ? 1 : a < 2816 ? 2 : a < 3200 ? 4 : implicitStep));")
        if stop is not None:
            if code.count("stopScore = 10401") != 1:
                raise ValueError("native stop boundary changed")
            code = code.replace("stopScore = 10401", f"stopScore = {stop}")
        terminal.write_text(code)
        if hard_bank is None:
            export_hard_columns(work)
        else:
            shutil.copyfile(hard_bank, work / "lean-hard.bin")
        executable = work / "terminal"
        flags = ["-std=c++20", "-O3", "-fsanitize=signed-integer-overflow",
                 "-fno-sanitize-recover=signed-integer-overflow", "-DOPPERMANN_PACKED_BATCH"]
        subprocess.run([os.environ.get("CXX", "c++"), *flags, terminal, "-o", executable], check=True)
        env = dict(os.environ, OPPERMANN_QUADRATIC_SUFFIX_FIRST="6", OPPERMANN_QUADRATIC_SUFFIX_LAST="5")
        with (output / "native-rows.tsv").open("w") as rows, (output / "native-budgets.log").open("w") as budgets:
            subprocess.run([executable], cwd=work, env=env, stdout=rows, stderr=budgets, check=True)
        tail = work / "common-tail.bin"
        if len(patches) == len(PATCHES) and tail.read_bytes() != (PROJECT / "data/terminal-packed-gap-shared-tail.bin").read_bytes():
            raise ValueError("native raw tail does not match the checked common vector")
        for name in ("affine-head-quotes.bin", "affine-head-masses.bin", "common-head-1604.bin", "common-tail.bin"):
            shutil.move(work / name, output / name)
        (output / "affine-native-shape.json").write_text(json.dumps({"widths": widths, "stop": stop}) + "\n")


def relative_tail_losses(output, budgets):
    path = output / "common-tail.bin"
    if not path.exists():
        shape_path = output / "affine-native-shape.json"
        if shape_path.exists():
            shape = json.loads(shape_path.read_text())
            if shape["widths"] or shape["stop"] is not None:
                raise ValueError("the mixed replay needs its own common relative tail")
        path = PROJECT / "data/terminal-packed-gap-shared-tail.bin"
    raw = [word for word, in iter_unpack("<Q", path.read_bytes())]
    base, length, scale = 9236, 19800, MOMENT_SCALE
    if len(raw) != length:
        raise ValueError("incomplete common relative tail")
    end = base + length-1
    ticks, precision = 21_100_100, 10**12
    negative = sum(max(0, after-value) for value, after in zip(raw, raw[1:] + [0], strict=True))
    positive = raw[0]+negative
    totals = []
    for power in range(1,5):
        total = 0
        for k, word in enumerate(raw, base):
            value, remainder = divmod(word*scale, k**power)
            total += value + (power % 2 == 1 and remainder > 0)
        totals.append(Fraction(total, scale))
    first, second, third, fourth = totals
    variation = Fraction(positive*ticks, precision) + Fraction(negative, 12001)
    if Fraction(length, base) + length*(Fraction(ticks, precision)+Fraction(1,12001)) > 5:
        raise ValueError("the common relative tail needs a larger rounding allowance")
    suffix = {}
    for line in (output / "native-budgets.log").read_text().splitlines():
        if line.startswith("tail "):
            lo, main, var = map(int, line.split()[1:])
            suffix[lo] = main+var
    losses = {}
    for lo, *_ in budgets:
        shift = lo-ROW_START
        secant = (base*end+shift*(base+end))*third - shift*base*end*fourth
        envelope = first-shift*second+shift**2*secant/((base+shift)*(end+shift))
        shared = (envelope+variation)/(lo-468)
        bound = rounded_up(shared.numerator, shared.denominator) + 3*length+5
        losses[lo] = bound-suffix[lo]
        if losses[lo] < 0:
            raise ValueError(f"the shared relative tail bound falls below the native charge at {lo}")
    return losses


def read_export(output):
    raw = (output / "affine-head-quotes.bin").read_bytes()
    if len(raw) != ROW_COUNT * HEAD_COUNT * 8:
        raise ValueError("incomplete affine head quote tape")
    width = 8 * HEAD_COUNT
    quotes = [tuple(n for n, in iter_unpack("<Q", raw[i:i+width])) for i in range(0, len(raw), width)]
    sample = tuple(n for n, in iter_unpack("<Q", (output / "common-head-1604.bin").read_bytes()))
    if sample != tuple(q[1604-START] for q in quotes) or (output / "common-head-1604.bin").read_bytes() != (
            PROJECT / "data/handoff-2026-12-03/quadratic/common-head-1604.bin").read_bytes():
        raise ValueError("the head tape does not match the retained raw column")
    raw = (output / "affine-head-masses.bin").read_bytes()
    if len(raw) != (LOW_END - START + (MID_END - LOW_END)//4) * 16:
        raise ValueError("incomplete affine head mass tape")
    masses = [int.from_bytes(raw[i:i+16], 'little') for i in range(0, len(raw), 16)]
    budgets = []
    for line in (output / "native-budgets.log").read_text().splitlines():
        if line.startswith("budget "):
            budgets.append(tuple(int(word) for word in line.split()[1:]))
    if [(row[0], row[1]) for row in budgets] != [(lo, lo+4) for lo in range(29504, 30812, 4)]:
        raise ValueError("incomplete native budget table")
    return quotes, masses, budgets


def fit_columns(columns, distance, right_anchor=(0, 1)):
    fit = []
    failed = negative = 0
    part, whole = right_anchor
    for values in columns:
        base = distance * values[0]
        slope = values[-1] - values[0]
        gaps = [distance*value - (base+j*slope) for j, value in enumerate(values)]
        lift = max(gaps)
        if part:
            # This second majorant adds a multiple of distance-j and is exact at the last row.
            correction = max(0, max(rounded_up(gap, distance-j) for j, gap in enumerate(gaps[:-1])))
            lift = rounded_up((whole-part)*lift+part*distance*correction, whole)
            slope -= part*correction//whole
        fit.append((base, slope, lift))
        failed += sum(gap > 0 for gap in gaps)
        negative += slope < 0
    print(f"{len(fit)} columns, {negative} negative slopes, {failed} raw secant failures, "
          f"{sum(lift == 0 for _, _, lift in fit)} zero lifts, maximum scaled lift {max(lift for _, _, lift in fit)}")
    return fit


def initial_bins(words):
    low_count, initial_count = LOW_END - START, MID_END - START
    return [*words[:low_count], *(max(words[i:i+4]) for i in range(low_count, initial_count, 4))]


def write_words(output, name, values):
    path = output / name
    path.write_bytes(pack(f"<{len(values)}Q", *values))
    return json.dumps(str(path))


def endpoint_words(fit, distance):
    return ([base+lift for base, _, lift in fit],
            [base+lift+distance*slope for base, slope, lift in fit])


def centered_moment(raw):
    scale = MOMENT_SCALE
    total = 0
    for k, (value, after) in enumerate(zip(raw[:-1], raw[1:], strict=True), MID_END):
        ticks = 50_000_000 if k+1 < 3584 else min(
            66_000_000, 21_100_000 + rounded_up(4*69315*(k+1)*10**12, 1_280_000_000 << ((k+1)//256)))
        total += (rounded_up(value*(6*k*k-3*k+2)*scale, 6*k**3)
                  + rounded_up(max(0, value-after)*ticks*scale, 10**12)
                  + rounded_up(max(0, after-value)*scale, 12001))
    return total


def initial_proof(output, quotes, moments, fit, upper, first, past, memory):
    name = f"QuadraticAffineInitial{first}To{past-1}"
    distance = len(quotes) - 1
    low_count = LOW_END - START
    middle_count = (MID_END - LOW_END)//4
    start_count = MID_END - START
    left, right = endpoint_words(fit, distance)
    left_moment, slope_moment = moments
    right_moment = left_moment + distance*slope_moment

    caps = {}
    for side, values in (("left", left), ("right", right)):
        caps[(side, "low")] = write_words(output, f"quadratic-low-{side}.bin", values[:low_count])
        caps[(side, "medium")] = write_words(output, f"quadratic-medium-{side}.bin", values[low_count:])
    source = f"""import OppermannP2.HalfTerminalQuadraticAffineDebit
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0

namespace {name}

private def lowLeftWords : FeeBlocks := fiveFeeBlocks% {caps[('left', 'low')]} {low_count}
private def lowRightWords : FeeBlocks := fiveFeeBlocks% {caps[('right', 'low')]} {low_count}
private def mediumLeftWords : FeeBlocks := fiveFeeBlocks% {caps[('left', 'medium')]} {middle_count}
private def mediumRightWords : FeeBlocks := fiveFeeBlocks% {caps[('right', 'medium')]} {middle_count}

def lowLeft (k : ℕ) : ℕ := lowLeftWords.get (k-1600)
def lowRight (k : ℕ) : ℕ := lowRightWords.get (k-1600)
def mediumLeft : ℕ → ℕ := mediumLeftWords.get
def mediumRight : ℕ → ℕ := mediumRightWords.get

theorem leftMoment : lowAffineMoment lowLeft+mediumAffineMoment mediumLeft={left_moment} :=
  fiveReceiptSum% {left_moment}

theorem rightMoment : lowAffineMoment lowRight+mediumAffineMoment mediumRight={right_moment} :=
  fiveReceiptSum% {right_moment}
"""
    for row in range(first, past):
        lo = ROW_START + ROW_WIDTH*row
        y = lo + ROW_WIDTH - 472
        orig = [rounded_up(value, y) for value in quotes[row][:start_count]]
        file = write_words(output, f"quadratic-row{row}-initial.bin", orig)
        a, b, den = distance-row, row, distance*distance*y
        source += f"""
namespace Row{row}

private def original : FeeBlocks := fiveFeeBlocks% {file} {start_count}
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up ({a}*lowLeft k+{b}*lowRight k) {den})) 1600 {low_count}=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up ({a}*mediumLeft i+{b}*mediumRight i) {den})) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤{upper[row]} := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up ({a}*lowLeft k+{b}*lowRight k) {den} :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up ({a}*mediumLeft i+{b}*mediumRight i) {den} :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:={a}) (b:={b}) (h:={den}) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤{upper[row]} := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row{row}
"""
    source += f"\n#print axioms Row{past-1}.initialDebit\n\nend {name}\n"
    write_module(output, name, source, memory)


def centered_proof(output, quotes, endpoints, moments, upper, through, first, past, memory, tight):
    name = f"QuadraticAffineCentered{first}To{past-1}"
    distance = len(quotes)-1
    count = through-MID_END
    theorem = "affine_centered_budget_tight" if tight else "affine_centered_budget"
    length_argument = " (by decide)" if tight else ""
    left, right = endpoints
    left_file = write_words(output, "quadratic-centered-left.bin", left)
    right_file = write_words(output, "quadratic-centered-right.bin", right)
    source = f"""import OppermannP2.HalfTerminalQuadraticAffineCentered
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace {name}

private def leftWords : FeeBlocks := fiveFeeBlocks% {left_file} {count+1}
private def rightWords : FeeBlocks := fiveFeeBlocks% {right_file} {count+1}
def left (k : ℕ) : ℕ := leftWords.get (k-3200)
def right (k : ℕ) : ℕ := rightWords.get (k-3200)

theorem leftMoment : absoluteCenteredMoment 3200 {count} left={moments[0]} :=
  fiveReceiptSum% {moments[0]}

theorem rightMoment : absoluteCenteredMoment 3200 {count} right={moments[1]} :=
  fiveReceiptSum% {moments[1]}
"""
    for row in range(first, past):
        y = ROW_START + ROW_WIDTH*(row+1) - 472
        orig = [rounded_up(value, y) for value in quotes[row][MID_END-START:through-START+2]]
        file = write_words(output, f"quadratic-row{row}-centered.bin", orig)
        a, b, den = distance-row, row, distance*distance*y
        cap = rounded_up(a*left[-1]+b*right[-1], den)
        boundary = centered_term(through, cap, orig[-1])
        source += f"""
namespace Row{row}

private def original : FeeBlocks := fiveFeeBlocks% {file} {count+2}
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up ({a}*left k+{b}*right k) {den}

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 {count+1}=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤{through}) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee {through} (cap {through}) (fee {through+1})={boundary} :=
  fiveReceiptSum% {boundary}

theorem centeredDebit : (∑ i∈range {count}, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee {through} (cap {through}) (fee {through+1})≤{upper[row]} := by
  have bound := {theorem} left right (first:=3200) (count:={count})
    (a:={a}) (b:={b}) (h:={den}) (by decide) (by decide){length_argument}
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range {count}, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      {upper[row]-boundary} := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row{row}
"""
    source += f"\n#print axioms Row{past-1}.relaxedQuote\n#print axioms Row{past-1}.centeredDebit\n\nend {name}\n"
    write_module(output, name, source, memory)


def scan(output, quotes, masses, budgets, through, pilot, tight, right_anchor):
    distance = len(quotes) - 1
    stop = through - START + 1
    scale = 2**70
    centered_count = through-MID_END
    rounding = 3*centered_count+3 if tight else 4*centered_count
    print("Low and medium mass bins through score 3199")
    raw_initial = [initial_bins(row) for row in quotes]
    initial_fit = fit_columns(zip(*raw_initial, strict=True), distance)
    moment0 = sum((base+lift)*mass for (base, _, lift), mass in zip(initial_fit, masses, strict=True))
    moment1 = sum(slope*mass for (_, slope, _), mass in zip(initial_fit, masses, strict=True))
    print(f"Initial moments {moment0} and {moment1}")
    print(f"Absolute centered scores 3200–{through}")
    centered_fit = fit_columns(zip(*(row[MID_END-START:stop] for row in quotes), strict=True), distance, right_anchor)
    left, right = endpoint_words(centered_fit, distance)
    centered_moments = (centered_moment(left), centered_moment(right))
    print(f"Centered moments {centered_moments[0]} and {centered_moments[1]}")
    initial_losses, initial_bounds, centered_losses, combined_losses, remaining = [], [], [], [], []
    centered_bounds, total_bounds, room_bounds, initial_upper, centered_upper = [], [], [], [], []
    records = []
    for j, (raw, initial, budget) in enumerate(zip(quotes, raw_initial, budgets, strict=True)):
        lo, hi, _, low_cost, medium_cost, *_, margin = budget
        height = hi - 472
        denominator = distance * height
        initial_exact = sum(rounded_up(rounded_up(value, height)*mass, scale)
                            for value, mass in zip(initial, masses, strict=True))
        if initial_exact != low_cost + medium_cost:
            raise ValueError(f"native initial debit differs at score {lo}")
        initial_affine = sum(rounded_up(rounded_up(base + j*slope + lift, denominator)*mass, scale)
                             for (base, slope, lift), mass in zip(initial_fit, masses, strict=True))
        initial_bound = rounded_up(moment0+j*moment1, denominator*scale)+2000
        initial_upper.append(initial_bound)
        if not initial_exact <= initial_affine <= initial_bound:
            raise ValueError(f"bad affine initial debit at score {lo}")
        old = [rounded_up(v, height) for v in raw[MID_END-START:stop+1]]
        new = [rounded_up(base+j*slope+lift, denominator) for base,slope,lift in centered_fit] + [old[-1]]
        if any(prior > raised for prior, raised in zip(old, new, strict=True)):
            raise ValueError(f"a corrected centered cap fell below its source at score {lo}")
        original_centered = sum(centered_term(k, x, y) for k, (x, y) in
                                enumerate(zip(old[:-1], old[1:], strict=True), MID_END))
        updated_centered = sum(centered_term(k, x, y) for k, (x, y) in
                               enumerate(zip(new[:-1], new[1:], strict=True), MID_END))
        centered_exact = updated_centered-original_centered
        centered_bound = (rounded_up((distance-j)*centered_moments[0]+j*centered_moments[1],
                                     distance*denominator*MOMENT_SCALE)
                          + rounding + centered_term(through, new[-2], new[-1]))
        if centered_bound < updated_centered:
            raise ValueError(f"bad affine centered debit at score {lo}")
        centered_upper.append(centered_bound)
        centered_bounds.append((centered_bound-original_centered, lo))
        total = initial_bound-initial_exact+centered_bound-original_centered
        total_bounds.append((total, lo))
        room_bounds.append((margin-total, lo))
        initial_loss = initial_affine-initial_exact
        initial_bound_loss = initial_bound-initial_exact
        initial_losses.append((initial_loss, lo))
        initial_bounds.append((initial_bound_loss, lo))
        centered_losses.append((centered_exact, lo))
        combined = initial_bound_loss+centered_exact
        combined_losses.append((combined, lo))
        remaining.append((margin-combined, lo))
        records.append((lo, hi, margin, initial_loss, initial_bound_loss, centered_exact,
                        centered_bound-original_centered, total, margin-total))
    print(f"maximum low and medium exact extra debit (debit,row score) {max(initial_losses)}")
    print(f"maximum low and medium two-moment extra debit with rounding {max(initial_bounds)}")
    print(f"maximum absolute centered extra debit {max(centered_losses)}")
    print(f"maximum combined extra debit {max(combined_losses)}")
    print(f"minimum native margin after both replacements {min(remaining)}")
    print(f"maximum centered two-moment additional debit with rounding {max(centered_bounds)}")
    print(f"maximum total extra debit using both pairs of moments {max(total_bounds)}")
    print(f"minimum native margin after both pairs of moments {min(room_bounds)}")
    has_seam = through < COMMON_END
    if has_seam:
        tail_losses = relative_tail_losses(output, budgets)
        minimum = min((room-tail_losses[lo], lo) for room, lo in room_bounds)
        print(f"maximum additional common relative tail debit {max((loss, lo) for lo, loss in tail_losses.items())}")
        print(f"minimum margin after affine head and common relative tail {minimum}")
    suffix = "-tight" if tight else ""
    if right_anchor[0]:
        suffix += f"-anchor-{right_anchor[0]}-{right_anchor[1]}"
    with (output / f"affine-budgets-through-{through}{suffix}.tsv").open("w") as table:
        fields = ("score_lo\tscore_hi\tnative_margin\tinitial_exact_extra\tinitial_moment_extra\t"
                  "centered_exact_extra\tcentered_moment_extra\ttotal_moment_extra\tremaining_margin")
        if has_seam:
            fields += "\tcommon_tail_extra\tjoint_margin"
        table.write(fields+"\n")
        for record in records:
            if has_seam:
                tail_loss = tail_losses[record[0]]
                record = (*record, tail_loss, record[-1]-tail_loss)
            table.write("\t".join(map(str, record))+"\n")
    if pilot is not None:
        first, past, memory = pilot
        initial_proof(output, quotes, (moment0, moment1), initial_fit, initial_upper, first, past, memory)
        centered_proof(output, quotes, (left, right), centered_moments, centered_upper, through, first, past, memory, tight)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--hard-bank", type=Path, help="reuse a quadratic hard table produced by export_terminal_hard.lean")
    parser.add_argument("--width-from", action="append", type=int, nargs=2, default=[], metavar=("SCORE", "WIDTH"),
                        help="use this width for implicit groups starting at or above SCORE")
    parser.add_argument("--stop-score", type=int, help="largest active prime-group score")
    parser.add_argument("--reuse", action="store_true", help="read the prior native export")
    parser.add_argument("--through", type=int, default=COMMON_END, help="last absolute score to replace")
    parser.add_argument("--pilot", type=int, nargs=2, metavar=("FIRST", "PAST"), help="generate a Lean batch of rows")
    parser.add_argument("--lean-memory", type=int, help="check the pilot with this Lean memory cap")
    parser.add_argument("--tight-rounding", action="store_true", help="reserve three per centered score plus three total")
    parser.add_argument("--right-anchor-blend", type=int, nargs=2, default=(0, 1), metavar=("PART", "WHOLE"),
                        help="blend this fraction of the last-row-exact centered majorant into the secant")
    args = parser.parse_args()
    output = args.output.resolve()
    if not MID_END <= args.through <= COMMON_END:
        parser.error("--through must lie between 3200 and 9236")
    if args.pilot and not 0 <= args.pilot[0] < args.pilot[1] <= ROW_COUNT:
        parser.error("the pilot rows must lie in [0, 327)")
    if args.lean_memory and not args.pilot:
        parser.error("--lean-memory requires --pilot")
    if args.reuse and (args.width_from or args.stop_score is not None):
        parser.error("group widths and stop score are stored in the existing native export")
    starts = [first for first, _ in args.width_from]
    if starts != sorted(set(starts)) or any(not 3200 <= first < 10400 or first % 2 or size % 2 or size < 2
                                           for first, size in args.width_from):
        parser.error("use increasing even implicit start scores and even widths of at least 2")
    if args.stop_score is not None and not 3200 <= args.stop_score <= 10400:
        parser.error("the stop score must be between 3200 and 10400")
    part, whole = args.right_anchor_blend
    if whole <= 0 or not 0 <= part <= whole:
        parser.error("the right-anchor fraction must lie between zero and one")
    if not args.reuse:
        export(output, args.archive.resolve(), args.hard_bank, args.width_from, args.stop_score)
    pilot = (*args.pilot, args.lean_memory) if args.pilot else None
    scan(output, *read_export(output), args.through, pilot, args.tight_rounding, args.right_anchor_blend)


if __name__ == "__main__":
    main()
