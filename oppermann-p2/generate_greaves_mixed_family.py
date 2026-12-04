"""Generate shared Greaves fee columns for score spans 128 and 64."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_greaves_lean_rows import ARCHIVE, BANK_END, PROJECT, Row, build_candidate_program
from generate_greaves_row37 import packed_width8, write_columns
from generate_greaves_row38 import write_margin_words


@dataclass(frozen=True)
class MixedRow(Row):
    span: int = 128

    @property
    def hi(self):
        return self.lo + self.span

    @property
    def packets(self):
        return (self.hi - 128 - self.start) // 32

    @property
    def extra(self):
        return (self.groups - 40) // 2

    @property
    def namespace(self):
        return f"OppermannP2.HalfGreaves.MixedFamily.{self.name}"


def family(first, lo, span, extras):
    return tuple(MixedRow(f"MixedRow{first+i}", lo+span*i, 40+2*extra,
                          bits=12, span=span) for i, extra in enumerate(extras))


FAMILIES = {
    128: family(38, 11776, 128, (1, 2, 3, 4, 6, 7)),
    64: family(44, 12544, 64, (2, 2, 2, 3, 3, 4, 4, 4)),
}


def emitter(prefix, namespace):
    def emit(name, imports, body):
        lines = "".join(f"import OppermannP2.{module}\n" for module in imports)
        destination = PROJECT / "OppermannP2" / f"{prefix}{name}.lean"
        destination.write_text(f"""{lines}
namespace {namespace}

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

{body}
end {namespace}
""")
    return emit


def candidates(program, row):
    cutoff = row.start+32*row.groups
    run = subprocess.run([str(program), str(row.lo), str(row.hi), str(row.bits), str(cutoff)],
                         check=True, text=True, stdout=subprocess.PIPE)
    data = {}
    for line in run.stdout.splitlines():
        words = line.split()
        if words[0] in ("prices", "masses"):
            data[words[0]] = list(map(int, words[1:]))
        elif words[0] == "span":
            if list(map(int, words[1:3])) != [row.lo, row.hi]:
                raise ValueError("wrong row returned by candidate program")
            data.update({k: int(v) for k,v in zip(words[3::2], words[4::2])})
    prices = data["prices"]
    if len(prices) != 32*row.packets or len(data["masses"]) != BANK_END-row.start:
        raise ValueError("unexpected marked-price or prime-mass length")
    caps = [max(prices[k:k+8]) for k in range(0, len(prices), 8)]
    return data, caps


def write_fee_words(row, caps):
    emit = emitter(row.module, row.namespace)
    words = packed_width8(caps, row.packets)
    emit("Data", ["HalfGreavesMixedFamily"], f"""
def row : FullExact.Row := ⟨{row.lo},{row.hi},{row.bits},40⟩

private def feeWords : Array ℕ := #[
{words}
]

def bounds (j s : ℕ) : ℕ := ((feeWords[j]?.getD 0) >>> (48*s)) % (2^48)
""")
    return emit


def write_margin(row, data, caps, emit):
    def width8_high_proof(start, count, old, result):
        if start % 8 or count % 8:
            raise ValueError("the marked tail block is not aligned to its width-eight fees")
        return f"""
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:={start//8}) (n:={count//8})
    (state:={old}) (result:={result}) (by decide) (by decide +kernel)"""

    emit("Arithmetic", [f"{row.module}Data", "HalfGreavesMixedMargin"], """
noncomputable def rowCost := MixedPhysical.cost row .eight bounds
""")
    low_batch, high_batch = (12, 24) if row.span == 64 else (4, 12)
    write_margin_words(row, data, caps, row.module, emit, high_proof=width8_high_proof,
                       low_chunks_per_module=low_batch, high_chunks_per_module=high_batch)


def write_profile(span, rows, imports):
    size = len(rows)
    prefix = f"HalfGreavesMixed{span}"
    namespace = f"OppermannP2.HalfGreaves.MixedFamily.Family{span}"
    emit = emitter(prefix, namespace)
    extra = "\n".join(f"  | {i} => {r.extra}" for i,r in enumerate(rows[:-1]))
    fees = "\n".join(f"  | {i} => {name}.bounds" for i,(name,_) in enumerate(imports[:-1]))
    emit("Data", ["HalfGreavesMixedFamily", *(module for _,module in imports)], f"""
open FullExact (Row Valid edgeAt PacketMargin packetCount)
open Reduced (Z)

private def rowAt (i : Fin {size}) : Row :=
  let lo := {rows[0].lo}+{span}*i.val
  ⟨lo,lo+{span},12,40⟩

private theorem row_valid (i : Fin {size}) : Valid (rowAt i) := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rowAt, edgeAt, Z] <;> omega

private def extraAt (i : Fin {size}) : ℕ :=
  match i.val with
{extra}
  | _ => {rows[-1].extra}

def profile : Profile {size} where
  row := rowAt
  extra := extraAt
  span := {span}
  valid := row_valid
  bits := fun _ => rfl
  span_eq := by intro i; simp [rowAt]
  extra_le := by decide +kernel

def bounds : SubpacketBound.Bounds {size} := fun i =>
  match i.val with
{fees}
  | _ => {imports[-1][0]}.bounds

noncomputable def check (c : ℕ) : Bool := checkColumn profile .eight bounds c

def CheckedColumns (first count : ℕ) : Prop := ∀ c : Fin count, check (first+c.val) = true

theorem joinColumns {{first left right : ℕ}}
    (before : CheckedColumns first left) (after : CheckedColumns (first+left) right) :
    CheckedColumns first (left+right) := by
  intro c
  by_cases small : c.val < left
  · exact before ⟨c.val, small⟩
  have c_lt := c.isLt
  have out := after ⟨c.val-left, by omega⟩
  change check ((first+left)+(c.val-left)) = true at out
  change check (first+c.val) = true
  rwa [show first+c.val = (first+left)+(c.val-left) by omega]

private theorem atZero {{P : ℕ → Prop}} {{limit c : ℕ}}
    (checked : ∀ i : Fin limit, P (0+i.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (checked ⟨c, valid⟩)

attribute [local irreducible] check checkColumn

theorem from_columns {{i : Fin {size}}} {{limit : ℕ}} (passed : CheckedColumns 0 limit)
    (length : packetCount (profile.row i) ≤ limit)
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (margin : PacketMargin (profile.row i) (MixedPhysical.cost (profile.row i) .eight (bounds i)))
    {{n : ℕ}} (score : InFiniteScore (profile.row i).lo (profile.row i).hi n) : HoldsAt n := by
  apply MixedFamily.row_of_columns theta root i _ margin score
  intro c hc
  have bound := atZero (P:=fun k => check k = true) passed (hc.trans_le length)
  unfold check at bound
  exact bound
""")
    return prefix, emit


def write_row_result(row, emit, profile_prefix, row_index, size):
    limit = row.packets
    span = row.span
    from_first = row.name == "MixedRow38"
    totals = "HalfGreavesRow38Totals" if from_first else f"{row.module}Totals"
    extra_open = "open MixedPhysical.Row38 (row bounds positive)\n" if from_first else ""
    power_range = ""
    if span == 128:
        lower, upper = row.lo//128, row.hi//128
        power_range = f"""
theorem holds_between_powers (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^{lower}-1 ≤ n) (upper : n ≤ 2^{upper}-1) : HoldsAt n :=
  holds theta root (finite_score_in_power_range (lower:={lower}) (upper:={upper})
    (by omega) (by omega))
"""
    emit("", [totals, f"{profile_prefix}Column{limit}"], f"""
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact (PacketMargin)
{extra_open}
private def index : Fin {size} := ⟨{row_index}, by decide⟩

attribute [local irreducible] MixedPhysical.cost

theorem holds (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (score : InFiniteScore row.lo row.hi n) : HoldsAt n := by
  have geometry : Family{span}.profile.row index = row := rfl
  have word : Family{span}.bounds index = bounds := rfl
  have margin : PacketMargin (Family{span}.profile.row index)
      (MixedPhysical.cost (Family{span}.profile.row index) .eight (Family{span}.bounds index)) := by
    rw [geometry, word]
    exact positive
  exact Family{span}.from_columns (i:=index) Family{span}.through{limit} (by decide) theta root margin score
{power_range}""")


def write_family_result(span, rows, emit):
    first, last = rows[0], rows[-1]
    branches = "\n".join(f"  · exact {row.name}.holds theta root lane" for row in rows)
    emit("", [row.module for row in rows], f"""
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem holds (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (score : InFiniteScore {first.lo} {last.hi} n) : HoldsAt n := by
  apply score_chain (width:={span}) (size:={len(rows)}) (by decide) score
  intro i hi lane
  interval_cases i
{branches}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("span", type=int, choices=FAMILIES)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--pilot", action="store_true", help="emit only fee words and profile")
    args = parser.parse_args()
    rows = FAMILIES[args.span]
    with TemporaryDirectory(prefix="oppermann-greaves-mixed-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve(),
                                          group_width=32, packet_width=32, packed=False)
        readings = [candidates(program, row) for row in rows]
    imports = []
    for i, (row, (data, caps)) in enumerate(zip(rows, readings)):
        if args.span == 128 and i == 0:
            imports.append(("OppermannP2.HalfGreaves.MixedPhysical.Row38", "HalfGreavesRow38Data"))
            continue
        emit = write_fee_words(row, caps)
        imports.append((row.name, f"{row.module}Data"))
        if not args.pilot:
            write_margin(row, data, caps, emit)
    prefix, emit = write_profile(args.span, rows, imports)
    if not args.pilot:
        last = rows[-1].packets
        write_columns(prefix=prefix, packets=last, emit=emit, stride=8,
                      boundaries=(row.packets for row in rows))
        for index, row in enumerate(rows):
            write_row_result(row, emitter(row.module, row.namespace), prefix, index, len(rows))
        write_family_result(args.span, rows, emit)


if __name__ == "__main__":
    main()
