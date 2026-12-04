"""Generate the cached width-32 Greaves certificates for rows 21–36."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from generate_greaves_lean_rows import (
    ARCHIVE, BANK_END, PROJECT, Row, build_candidate_program, candidates,
    high_chunks, low_chunks,
)


PREFIX = "HalfGreavesFamily9600"
NAMESPACE = "OppermannP2.HalfGreaves.CachedProfile.Family9600"
ROWS = range(21, 37)


def write_module(name, imports, content):
    lines = "".join(f"import OppermannP2.{module}\n" for module in imports)
    (PROJECT / "OppermannP2" / f"{PREFIX}{name}.lean").write_text(
        f"{lines}\nnamespace {NAMESPACE}\n\nset_option Elab.async false\n"
        f"set_option maxRecDepth 50000\nset_option maxHeartbeats 0\n"
        f"set_option exponentiation.threshold 100000\n\n{content}\nend {NAMESPACE}\n"
    )


def fee_data(program):
    for row in ROWS:
        r = Row(f"R{row}", 7040+128*(row-1), 40, bits=12)
        _, data = candidates(program, r, group_width=32)
        fees = data["prices"]
        assert len(fees) % 32 == 0
        caps = [max(fees[k:k+32]) for k in range(0, len(fees), 32)]
        yield row, r, data, caps


def write_data(rows):
    arrays = "\n\n".join(f"private def fees{row} : Array ℕ := #[" + ", ".join(map(str, caps)) + "]"
                        for row, _, _, caps in rows)
    arms = "\n".join(f"  | {row-21} => fees{row}" for row in ROWS if row < 36)
    write_module("Data", ["HalfGreavesCachedProfile", "HalfGreavesDescriptor4096"], f"""
open DescriptorCache (descriptors4096 descriptors4096_verified)

{arrays}

private def feeRow (i : ℕ) : Array ℕ :=
  match i with
{arms}
  | _ => fees36

def bounds : PacketBounds 16 := fun i j => (feeRow i.val)[j]?.getD 0

noncomputable def check (c : ℕ) : Bool := checkColumn profile4096 descriptors4096 bounds c

def CheckedColumns (first count : ℕ) : Prop := ∀ c : Fin count, check (first+c.val) = true

theorem joinColumns {{first left right : ℕ}}
    (before : CheckedColumns first left) (after : CheckedColumns (first+left) right) :
    CheckedColumns first (left+right) := by
  intro j
  by_cases small : j.val < left
  · exact before ⟨j.val, small⟩
  have j_lt := j.isLt
  have out := after ⟨j.val-left, by omega⟩
  change check ((first+left)+(j.val-left)) = true at out
  change check (first+j.val) = true
  rwa [show first+j.val = (first+left)+(j.val-left) by omega]
""")


def write_margins(rows):
    for row, r, data, caps in rows:
        prices = [cap for cap in caps for _ in range(32)]
        low, left = low_chunks(r, prices, data["masses"])
        high, right = high_chunks(r, prices)
        base, marks, squares = data["base"], low+high, data["squares"]
        margin = base*(r.lo-256)//r.lo - marks - squares
        if margin <= 0:
            raise ValueError(f"row {row} has nonpositive packet margin {margin}")
        print(f"packet margin row {row}: {margin}", flush=True)
        power, count = row+54, len(caps)
        write_module(f"Margin{row}", [f"{PREFIX}Transfer", "HalfGreavesReducedArithmetic"], f"""
open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)
open FullExact (PacketMargin packetCount)

namespace R{row}

abbrev index : Fin 16 := ⟨{row-21}, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index
{''.join(left)}
{''.join(right)}
theorem base_word : baseWord row.lo row.bits = {base} := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = {marks} :=
  (markWord rowCost (Z row) (Y row) throughLow{BANK_END-r.start} throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = {squares} := by decide +kernel

theorem net_word : (({base}*(Y row-256)/Y row:ℕ):ℤ) - {marks} -
    squareWords row.lo row.hi row.bits Grid.Q = {margin} := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 {count}) (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^{power}-1 ≤ n) (upper : n ≤ 2^{power+1}-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:={power}) (upper:={power+1})
    (by omega : 2^{power} ≤ n+1) (by omega : n+1 ≤ 2^{power+1})
  have fit : packetCount (profile4096.row index) ≤ {count} := by decide
  exact @row_from_prefix theta root index {count} checked fit positive n score

end R{row}
""")
        write_module(f"Row{row}", [f"{PREFIX}Margin{row}", f"{PREFIX}Column{count}"], f"""
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row{row} (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^{power}-1 ≤ n) (upper : n ≤ 2^{power+1}-1) : HoldsAt n :=
  R{row}.from_columns through{count} theta root lower upper
""")


def write_columns():
    previous = f"{PREFIX}Data"
    for lo in range(0, 312, 4):
        hi = lo+4
        join = f"column{hi}" if not lo else f"@joinColumns 0 {lo} 4 through{lo} column{hi}"
        leaves = "\n".join(f"private theorem check{i} : check {i} = true := by decide +kernel\n"
                           for i in range(lo, hi))
        branches = "\n".join(f"  · exact check{i}" for i in range(lo, hi))
        write_module(f"Column{hi}", [previous], f"""
{leaves}
private theorem column{hi} : CheckedColumns {lo} 4 := by
  intro i
  fin_cases i
{branches}

theorem through{hi} : CheckedColumns 0 {hi} := {join}
""")
        previous = f"{PREFIX}Column{hi}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-greaves-family-9600-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve(),
                                          group_width=32, packet_width=32, packed=False)
        rows = list(fee_data(program))
    write_data(rows)
    write_margins(rows)
    write_columns()


if __name__ == "__main__":
    main()
