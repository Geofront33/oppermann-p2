"""Generate the exact-bank Greaves row 37 certificate with width-8 fees."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from generate_greaves_lean_rows import (
    ARCHIVE, BANK_END, PROJECT, Row, build_candidate_program, candidates,
    high_chunks, low_chunks,
)


PREFIX = "HalfGreavesRow37"
NAMESPACE = "OppermannP2.HalfGreaves.SubpacketBound.ExactRow37"
ROW = Row("ExactThirtySeventh", 11648, 40, bits=12)
PACKETS = (ROW.lo-ROW.start)//32


def write_module(name, imports, content):
    lines = "".join(f"import OppermannP2.{module}\n" for module in imports)
    (PROJECT / "OppermannP2" / f"{PREFIX}{name}.lean").write_text(
        f"{lines}\nnamespace {NAMESPACE}\n\nset_option Elab.async false\n"
        f"set_option maxRecDepth 50000\nset_option maxHeartbeats 0\n"
        f"set_option exponentiation.threshold 100000\n\n{content}\nend {NAMESPACE}\n"
    )


def packed_width8(caps, packets):
    if len(caps) != 4*packets or any(not 0 <= x < 2**48 for x in caps):
        raise ValueError("invalid width-8 fee words")
    packed = [hex(sum(caps[i+j] << (48*j) for j in range(4))) for i in range(0, len(caps), 4)]
    return ",\n".join("  " + ", ".join(packed[i:i+4]) for i in range(0, len(packed), 4))


def write_data(caps):
    words = packed_width8(caps, PACKETS)
    write_module("Data", ["HalfGreavesSubpacketPilot"], f"""
open Row37Pilot (profile)
open DescriptorCache (descriptors4096)

private def feeWords : Array ℕ := #[
{words}
]

def bounds : Bounds 1 := fun _ j s => (((feeWords[j]?.getD 0) >>> (48*s)) % (2^48))

noncomputable def check (c : ℕ) : Bool := checkColumn profile descriptors4096 .eight bounds c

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


def write_columns(*, prefix=PREFIX, packets=PACKETS, emit=write_module, stride=4, boundaries=()):
    previous = f"{prefix}Data"
    lo = 0
    stops = sorted({*range(stride, packets, stride), *boundaries, packets})
    for hi in stops:
        count = hi-lo
        name = f"Column{hi}"
        join = f"column{hi}" if not lo else f"@joinColumns 0 {lo} {count} through{lo} column{hi}"
        leaves = "\n".join(f"private theorem check{i} : check {i} = true := by decide +kernel\n"
                           for i in range(lo, hi))
        branches = "\n".join(f"  · exact check{i}" for i in range(lo, hi))
        emit(name, [previous], f"""
{leaves}
private theorem column{hi} : CheckedColumns {lo} {count} := by
  intro i
  fin_cases i
{branches}

theorem through{hi} : CheckedColumns 0 {hi} := {join}
""")
        previous = f"{prefix}{name}"
        lo = hi


def write_blocks(kind, chunks, *, prefix=PREFIX, emit=write_module, chunks_per_module=4):
    previous = f"{prefix}Arithmetic"
    for i in range(0, len(chunks), chunks_per_module):
        name = f"{kind}{i//chunks_per_module}"
        body = "open Reduced (lowPart joinLow highAcc joinHigh)\n" + "".join(chunks[i:i+chunks_per_module])
        emit(name, [previous], body)
        previous = f"{prefix}{name}"
    return previous


def write_margin(data, caps):
    write_module("Arithmetic", [f"{PREFIX}Data", "HalfGreavesReducedArithmetic"], """
open Row37Pilot (profile)

abbrev rowIndex : Fin 1 := ⟨0, by decide⟩
noncomputable def rowCost := cost profile .eight bounds rowIndex
""")
    costs = [fee for fee in caps for _ in range(8)]
    low, left = low_chunks(ROW, costs, data["masses"])
    high, right = high_chunks(ROW, costs)
    base, marks, squares = data["base"], low+high, data["squares"]
    margin = base*(ROW.lo-256)//ROW.lo - marks - squares
    if margin <= 0:
        raise ValueError(f"nonpositive row 37 margin {margin}")
    print(f"row 37 width-8 packet margin: {margin}", flush=True)
    lfile = write_blocks("Low", left)
    rfile = write_blocks("High", right)
    write_module("Totals", [lfile, rfile], f"""
open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open DescriptorCache (descriptors4096 descriptors4096_verified)
open Row37Pilot (row profile)
open Reduced (Y Z markWord)
open FullExact (PacketMargin packetCount)

theorem base_word : baseWord row.lo row.bits = {base} := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = {marks} :=
  (markWord rowCost (Z row) (Y row) throughLow{BANK_END-ROW.start} throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = {squares} := by decide +kernel

theorem net_word : (({base}*(Y row-256)/Y row:ℕ):ℤ) - {marks} -
    squareWords row.lo row.hi row.bits Grid.Q = {margin} := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords check checkColumn cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

private theorem atZero {{P : ℕ → Prop}} {{limit c : ℕ}}
    (checked : ∀ j : Fin limit, P (0+j.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (checked ⟨c, valid⟩)

private theorem row_checks (passed : CheckedColumns 0 {PACKETS}) (c : ℕ)
    (hc : c < packetCount (profile.row rowIndex)) :
    checkColumn profile descriptors4096 .eight bounds c = true := by
  have checked : check c = true := atZero (P:=fun k => check k = true) passed hc
  unfold check at checked
  exact checked

theorem from_columns (passed : CheckedColumns 0 {PACKETS}) (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^91-1 ≤ n) (upper : n ≤ 2^92-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=91) (upper:=92)
    (by omega : 2^91 ≤ n+1) (by omega : n+1 ≤ 2^92)
  exact @SubpacketBound.row_of_columns theta root 1 profile descriptors4096 descriptors4096_verified
    .eight bounds rowIndex (row_checks passed) positive n score
""")
    write_module("", [f"{PREFIX}Totals", f"{PREFIX}Column{PACKETS}"], f"""
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row37 (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^91-1 ≤ n) (upper : n ≤ 2^92-1) : HoldsAt n :=
  from_columns through{PACKETS} theta root lower upper
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-greaves-row37-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve(),
                                          group_width=32, packet_width=32, packed=False)
        _, data = candidates(program, ROW, group_width=32)
    prices = data["prices"]
    caps = [max(prices[k:k+8]) for k in range(0, len(prices), 8)]
    write_data(caps)
    write_columns()
    write_margin(data, caps)


if __name__ == "__main__":
    main()
