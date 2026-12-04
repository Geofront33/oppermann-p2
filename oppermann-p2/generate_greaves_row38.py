"""Generate the width-8 fee replay for row 38 and its first analytic group."""

import argparse
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

from generate_greaves_lean_rows import (
    ARCHIVE, BANK_END, PROJECT, Row, build_candidate_program, candidates,
    high_chunks, low_chunks,
)
from generate_greaves_row37 import packed_width8, write_blocks, write_columns


PREFIX = "HalfGreavesRow38"
NAMESPACE = "OppermannP2.HalfGreaves.MixedPhysical.Row38"
ROW = Row("MixedThirtyEighth", 11776, 40, bits=12)
CAP = 2880
PACKETS = (ROW.lo-ROW.start)//32


def write_module(name, imports, content):
    lines = "".join(f"import OppermannP2.{module}\n" for module in imports)
    (PROJECT / "OppermannP2" / f"{PREFIX}{name}.lean").write_text(
        f"{lines}\nnamespace {NAMESPACE}\n\nset_option Elab.async false\n"
        f"set_option maxRecDepth 50000\nset_option maxHeartbeats 0\n"
        f"set_option exponentiation.threshold 100000\n\n{content}\nend {NAMESPACE}\n"
    )


def write_data(caps):
    words = packed_width8(caps, PACKETS)
    write_module("Data", ["HalfGreavesMixedWords"], f"""
def row : FullExact.Row := ⟨{ROW.lo},{ROW.hi},{ROW.bits},{ROW.groups}⟩

theorem valid : FullExact.Valid row := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

private def feeWords : Array ℕ := #[
{words}
]

def bounds (j s : ℕ) : ℕ := ((feeWords[j]?.getD 0) >>> (48*s)) % (2^48)

noncomputable def check (j : ℕ) : Bool := checkPacket row 1 .eight bounds j

def CheckedColumns (first count : ℕ) : Prop := ∀ j : Fin count, check (first+j.val) = true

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


def write_margin_words(row, data, caps, prefix, emit, *, tail="", high_proof=None,
                       low_chunks_per_module=4, high_chunks_per_module=4):
    costs = [fee for fee in caps for _ in range(8)]
    y = row.hi-128
    low, left = low_chunks(row, costs, data["masses"])
    high, right = high_chunks(row, costs, proof=high_proof)
    base, marks, squares = data["base"], low+high, data["squares"]
    margin = base*(y-256)//y - marks - squares
    if margin <= 0:
        raise ValueError(f"nonpositive {prefix} margin {margin}")
    print(f"{prefix} width-8 packet margin: {margin}", flush=True)
    lfile = write_blocks("Low", left, prefix=prefix, emit=emit, chunks_per_module=low_chunks_per_module)
    rfile = write_blocks("High", right, prefix=prefix, emit=emit, chunks_per_module=high_chunks_per_module)
    emit("Totals", [lfile, rfile], f"""
open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z markWord)
open FullExact (PacketMargin packetCount)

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

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic
{tail}""")


def write_margin(data, caps):
    write_module("Arithmetic", [f"{PREFIX}Data", "HalfGreavesReducedArithmetic"], """
noncomputable def rowCost := MixedPhysical.cost row .eight bounds
""")
    write_margin_words(ROW, data, caps, PREFIX, write_module, tail=f"""
attribute [local irreducible] check checkPacket cost

private theorem atZero {{P : ℕ → Prop}} {{limit j : ℕ}}
    (checked : ∀ i : Fin limit, P (0+i.val)) (valid : j < limit) : P j :=
  Eq.mp (congrArg P (Nat.zero_add j)) (checked ⟨j, valid⟩)

private theorem row_checks (passed : CheckedColumns 0 {PACKETS}) (j : ℕ)
    (hj : j < packetCount row) : checkPacket row 1 .eight bounds j = true := by
  have checked : check j = true := atZero (P:=fun i => check i = true) passed hj
  unfold check at checked
  exact checked

theorem from_columns (passed : CheckedColumns 0 {PACKETS}) (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^92-1 ≤ n) (upper : n ≤ 2^93-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=92) (upper:=93)
    (by omega : 2^92 ≤ n+1) (by omega : n+1 ≤ 2^93)
  exact @row_of_packets theta root row valid rfl 1 (by decide) .eight bounds (row_checks passed) positive n score
""")
    write_module("", [f"{PREFIX}Totals", f"{PREFIX}Column{PACKETS}"], f"""
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem row38 (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^92-1 ≤ n) (upper : n ≤ 2^93-1) : HoldsAt n :=
  from_columns through{PACKETS} theta root lower upper
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-greaves-row38-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve(),
                                          group_width=32, packet_width=32, packed=False)
        # The C++ reader takes a cutoff score instead of the mixed group count.
        cutoff = replace(ROW, groups=(CAP-ROW.start)//32)
        _, data = candidates(program, cutoff, group_width=32)
    prices = data["prices"]
    caps = [max(prices[k:k+8]) for k in range(0, len(prices), 8)]
    write_data(caps)
    write_columns(prefix=PREFIX, packets=PACKETS, emit=write_module)
    write_margin(data, caps)


if __name__ == "__main__":
    main()
