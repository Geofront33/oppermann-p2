"""Generate fee bounds and Lean kernel checks for the shared rows 18–20."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from generate_greaves_lean_rows import (
    ARCHIVE, BANK_END, PROJECT, Row, build_candidate_program, candidates,
    high_chunks, low_chunks,
)


PREFIX = "HalfGreavesFamily9216"
NAMESPACE = "OppermannP2.HalfGreaves.FullExact.Family9216"
ROWS = (Row("Eighteenth", 9216, 28, bits=10), Row("Nineteenth", 9344, 28, bits=10),
        Row("Twentieth", 9472, 28, bits=10))


def write_module(name, imports, content):
    lines = "".join(f"import OppermannP2.{module}\n" for module in imports)
    (PROJECT / "OppermannP2" / f"{name}.lean").write_text(
        f"{lines}\nnamespace {NAMESPACE}\n\nset_option Elab.async false\n"
        f"set_option maxRecDepth 50000\nset_option maxHeartbeats 0\n"
        f"set_option exponentiation.threshold 100000\n\n{content}\nend {NAMESPACE}\n"
    )


def fees_and_margins(program):
    fees = []
    for index, row in enumerate(ROWS, start=17):
        _, data = candidates(program, row, group_width=32)
        words = data["prices"]
        assert len(words) % 32 == 0
        caps = [max(words[k:k+32]) for k in range(0, len(words), 32)]
        fees.append(caps)
        prices = [cap for cap in caps for _ in range(32)]
        low, left = low_chunks(row, prices, data["masses"])
        high, right = high_chunks(row, prices)
        base, marks, squares = data["base"], low+high, data["squares"]
        margin = base*(row.lo-256)//row.lo - marks - squares
        if margin <= 0:
            raise ValueError(f"row {index+1} has nonpositive packet margin {margin}")
        print(f"packet margin row {index+1}: {margin}", flush=True)
        write_module(f"{PREFIX}Margin{index+1}", [f"{PREFIX}Data", "HalfGreavesReducedArithmetic"], f"""
open LegendreP2
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)

namespace R{index+1}
def row := firstFamilyRow ⟨{index},by decide⟩
noncomputable def rowCost := boundCost bounds ⟨{index},by decide⟩
{''.join(left)}
{''.join(right)}
theorem base_word : baseWord row.lo row.bits = {base} := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = {marks} :=
  (markWord rowCost (Z row) (Y row) throughLow{BANK_END-row.start} throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = {squares} := by decide +kernel

theorem net_word : (({base}*(Y row-256)/Y row:ℕ):ℤ) - {marks} -
    squareWords row.lo row.hi row.bits Grid.Q = {margin} := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)
end R{index+1}
""")
    packed = ",\n".join("  #[" + ", ".join(map(str, caps)) + "]" for caps in fees)
    write_module(f"{PREFIX}Data", ["HalfGreavesFamilyBound"], f"""
def bounds : PacketBounds :=
  let data : Array (Array ℕ) := #[
{packed}
  ]
  fun i j => (data[i.val-17]?.getD #[])[j]?.getD 0

def CheckedColumns (first count : ℕ) : Prop :=
  ∀ c : Fin count, checkBound bounds 10 17 20 (first+c.val) = true

theorem joinColumns {{first left right : ℕ}}
    (before : CheckedColumns first left) (after : CheckedColumns (first+left) right) :
    CheckedColumns first (left+right) := by
  intro j
  by_cases small : j.val < left
  · exact before ⟨j.val, small⟩
  have j_lt := j.isLt
  have out := after ⟨j.val-left, by omega⟩
  change checkBound bounds 10 17 20 ((first+left)+(j.val-left)) = true at out
  change checkBound bounds 10 17 20 (first+j.val) = true
  rwa [show first+j.val = (first+left)+(j.val-left) by omega]
""")


def write_columns():
    # Both endpoints stay as module boundaries: row 18 needs 248 columns,
    # while the three-row tranche needs 256.
    starts = [(lo, 4) for lo in range(0, 256, 4)]
    previous = f"{PREFIX}Data"
    for lo, size in starts:
        hi = lo+size
        module = f"{PREFIX}Column{hi}"
        join = (f"column{hi}" if not lo else
                f"@joinColumns 0 {lo} {size} through{lo} column{hi}")
        lanes = range(lo, hi)
        leaves = "\n".join(f"private theorem check{i} : checkBound bounds 10 17 20 {i} = true := by\n"
                           f"  decide +kernel\n" for i in lanes)
        branches = "\n".join(f"  · exact check{i}" for i in lanes)
        write_module(module, [previous], f"""
{leaves}
private theorem column{hi} : CheckedColumns {lo} {size} := by
  intro i
  fin_cases i
{branches}

theorem through{hi} : CheckedColumns 0 {hi} :=
  {join}
""")
        previous = module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-greaves-family-9216-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve(),
                                          group_width=32, packet_width=32, packed=False)
        fees_and_margins(program)
    write_columns()


if __name__ == "__main__":
    main()
