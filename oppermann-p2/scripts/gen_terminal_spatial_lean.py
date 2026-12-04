#!/usr/bin/env python3
"""Generate the chunked Lean readouts for one terminal spatial anchor."""

import argparse
from pathlib import Path
from struct import unpack
from string import ascii_uppercase

from gen_terminal_1837_spatial import exact_row


def write_sources(project, height, cutoff, mark, blocked=False, library="OppermannP2.Analytic"):
    directory = project.joinpath(*library.split("."))
    directory.mkdir(parents=True, exist_ok=True)
    start, stop = cutoff // 4, (mark + 3) // 4 - 21
    count = stop - start
    level_file = project / "data" / f"terminal-{height}.levels"
    choice_file = project / "data" / f"terminal-{height}.spatial.tsv"
    levels = unpack(f"<{count}H", level_file.read_bytes())
    choices, charges = zip(*(exact_row(i, level, height, cutoff, mark)
                             for i, level in enumerate(levels, start)))
    chosen = [tuple(map(int, line.split())) for line in choice_file.read_text().splitlines()]
    if chosen != list(choices):
        raise ValueError(f"{choice_file} differs from the generated choices")

    prefix = f"OppermannP2.D9Terminal.H{height}"
    input_name = f"D9TerminalSpatialInput{height}"
    input_body = f'''import OppermannP2.Analytic.D9TerminalSpatialCertificate

/-! Exact inputs for terminal height {height}. -/

namespace {prefix}

open Finset
open D9TerminalFirst (RectangleChoice)

set_option Elab.async false
set_option maxRecDepth 16000

def anchor : Anchor := ⟨{height},{cutoff},{mark}⟩

theorem bits_eq : anchor.bits = Ico {start} {stop} := rfl

private def levelsData : Array ℕ := terminalSpatialLevels% {height} {count}
private def choicesData : Array (Array ℕ) := terminalSpatialChoices% {height} {count}

def level (i : ℕ) : ℕ := levelsData[i-{start}]?.getD 0

def choice (i : ℕ) : RectangleChoice :=
  let row := choicesData[i-{start}]?.getD #[]
  let read (j : ℕ) := row[j]?.getD 0
  ⟨decide (read 0%2=1),decide (2 ≤ read 0),read 1,
    ⟨read 2,read 3,read 4,read 5⟩,read 6⟩

def anchorWord (i : ℕ) : ℕ := spatialWord anchor (choice i) i

end {prefix}
'''
    if blocked:
        input_body = input_body.replace("import OppermannP2.Analytic.D9TerminalSpatialCertificate",
                                        "import OppermannP2.Analytic.D9TerminalSpatialInputBlocks")
        input_body = input_body.replace(
            f"Array (Array ℕ) := terminalSpatialChoices% {height} {count}",
            f"Array (Array (Array ℕ)) := terminalSpatialChoiceBlocks% {height} {count}")
        input_body = input_body.replace(
            f"  let row := choicesData[i-{start}]?.getD #[]",
            f"  let k := i-{start}\n"
            "  let block := choicesData[k/64]?.getD #[]\n"
            "  let row := block[k%64]?.getD #[]")
    (directory / (input_name + ".lean")).write_text(input_body)

    ends = list(range(start, stop, 64)) + [stop]
    spans = [(a, b, sum(charges[a-start:b-start])) for a, b in zip(ends, ends[1:])]
    imports = []
    for group, first in enumerate(range(0, len(spans), 4)):
        name = f"D9TerminalSpatialCheck{height}{ascii_uppercase[group]}"
        imports.append(name)
        chunks = []
        for k in range(first, min(first+4, len(spans))):
            a, b, total = spans[k]
            chunks.append(
                f"theorem span_checked_{k} : checkSpan anchor level choice {a} {b-a} = true := by decide +kernel\n"
                f"theorem span_cost_{k} : ∑ i∈Ico {a} {b}, anchorWord i = {total} := by decide +kernel\n"
            )
        piece = f'''import {library}.{input_name}

/-! Kernel replay for a contiguous part of the terminal spatial data. -/

namespace {prefix}

open Finset

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

''' + "\n".join(chunks) + f"\nend {prefix}\n"
        (directory / (name + ".lean")).write_text(piece)

    body = "\n".join(f"import {library}.{name}" for name in imports)
    body += f'''

/-! The complete spatial certificate for terminal height {height}. -/

namespace {prefix}

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {{i : ℕ}} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
'''
    for k, (_, end, _) in enumerate(spans):
        if k + 1 == len(spans):
            body += f"  exact checkSpan_sound span_checked_{k} (by omega) (by omega)\n"
        else:
            body += (f"  by_cases before{k} : i < {end}\n"
                     f"  · exact checkSpan_sound span_checked_{k} (by omega) (by omega)\n")
    body += f"\ntheorem anchor_total : ∑ i∈Ico {start} {stop}, anchorWord i = {sum(charges)} := by\n"
    total = spans[0][2]
    for k, (_, end, cost) in enumerate(spans[1:], 1):
        total += cost
        prev = "span_cost_0" if k == 1 else f"joined_{k-1}"
        if k + 1 == len(spans):
            body += f"  exact combine_cost anchorWord {prev} span_cost_{k} (by decide) (by decide)\n"
        else:
            body += (f"  have joined_{k} : ∑ i∈Ico {start} {end}, anchorWord i = {total} :=\n"
                     f"    combine_cost anchorWord {prev} span_cost_{k} (by decide) (by decide)\n")
    body += f'''
def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := {sum(charges)}
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end {prefix}
'''
    data_name = f"D9TerminalSpatialData{height}"
    (directory / (data_name + ".lean")).write_text(body)
    return [input_name, *imports, data_name], sum(charges), count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("mark", type=int)
    parser.add_argument("--blocked", action="store_true",
                        help="Use short indexed blocks for the rectangle choices")
    args = parser.parse_args()
    names, _, _ = write_sources(Path(__file__).resolve().parent.parent,
                                args.height, args.cutoff, args.mark, args.blocked)
    print(" ".join(names))


if __name__ == "__main__":
    main()
