#!/usr/bin/env python3
"""Export the first joint row's witnesses and a small clamped replay tile."""

import argparse
import csv
from dataclasses import dataclass
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
TRACE_POINTER = Path("/tmp/oppermann-latest-joint-trace-dir")
LEAN_OUTPUT = ROOT / "OppermannP2/HalfJointFirstClampedData.lean"
ROW_LO, ROW_HI = 13000, 13128
PHYS, TOP, MASTER_Y, Y, D, Z = 12600, 13639, 12728, 12792, -672, 2048
OFFSETS = (0, 4, 16, 32, 48, 64, 96, 128, 160, 192, 256, 320, 384, 512, 672, 896, 1000)
LIMBS, BITS = 32, 64
SEED_CHUNK, STEP_CHUNK = 24, 8


def replace_once(source, anchor, addition):
    if source.count(anchor) != 1:
        raise ValueError(f"the archived shared.cpp does not match {anchor!r}")
    return source.replace(anchor, addition)


def instrument(source):
    source = replace_once(source, "  cutList.push_back(Z);", r"""
  std::ofstream clampedCells("first-clamped-cells.csv");
  std::ofstream clampedGroups("first-clamped-groups.csv");
  const int firstRowOffset = e - 13000;
  auto recordClamped = [&](int stage, int level, const Factor* changed) {
    if (changed) {
      const Factor& f = *changed;
      clampedGroups << stage << "," << f.score << "," << f.size;
      for (size_t j=0; j<f.lo.size(); ++j)
        clampedGroups << "," << f.lo[j] << "," << f.hi[j];
      clampedGroups << "\n";
    }
    if (stage > 1)
      return;
    if (ml != 1 || firstRowOffset % laneSize != 0)
      throw std::logic_error("unexpected first-row channel geometry");
    for (int x=firstRowOffset; x<=S; x+=laneSize)
      clampedCells << stage << "," << level << "," << x-firstRowOffset << ","
                   << p[x] << "," << n[x] << "," << P[0][x] << "," << N[0][x] << ","
                   << P[1][x] << "," << N[1][x] << "\n";
  };
  recordClamped(0, Z, nullptr);
  cutList.push_back(Z);""")
    source = replace_once(source, "    N.swap(NN);", """
    N.swap(NN);
    recordClamped(static_cast<int>(cutList.size()) - 1, v, &f);""")
    source = replace_once(source, "  auto score = [&](int e, int high) {", """
  std::ofstream clampedWitnesses("first-clamped-witnesses.csv");
  auto score = [&](int e, int high) {""")
    return replace_once(source, """      const auto [best, bestCode] = choose(e, high, k);
      f[k - Z] = ceildiv(std::max<i64>(0, best), Y);""", r"""      const auto [best, bestCode] = choose(e, high, k);
      f[k - Z] = ceildiv(std::max<i64>(0, best), Y);
      if (e == 13000 && high == 13128) {
        const int option = bestCode / 1024;
        const int offset = E - e;
        const int localAddress = ((k + offset + 4) / 4) * 4 + offsets[option] - offset;
        clampedWitnesses << k << "," << bestCode % 1024 << "," << option << ","
                         << localAddress << "," << best << "," << f[k-Z] << "\n";
      }""")


def read_csv(source):
    with source.open(newline="") as stream:
        return [tuple(map(int, entry)) for entry in csv.reader(stream)]


@dataclass(frozen=True)
class Group:
    score: int
    size: int
    lower: tuple[int, ...]
    upper: tuple[int, ...]


def export(trace, work):
    finite = work / "finite"
    shutil.copytree(trace / "numerical-verification/finite", finite)
    source = finite / "shared.cpp"
    source.write_text(instrument(source.read_text()))
    shutil.copy2(trace / "wheel2310.bin", work)
    program = work / "shared-first-clamped"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
         "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
         str(source), "-o", str(program)],
        cwd=work,
        check=True,
    )
    result = subprocess.run(
        [str(program), "--earlier", str(ROW_LO), str(ROW_HI), str(D), "16", "128"],
        cwd=work, check=True, text=True, capture_output=True,
    )
    lines = result.stdout.splitlines()
    first = tuple(map(int, lines[0].split()))
    if len(lines) != 1 or first[:2] != (ROW_LO, ROW_HI) or first[2] <= 0:
        raise ValueError(f"the archived first row did not keep its margin: {result.stdout!r}")
    print(result.stderr, end="")
    print(result.stdout, end="")
    original = trace / "first-fees.csv"
    if original.is_file() and read_csv(work / "first-fees.csv") != read_csv(original):
        raise ValueError("the instrumented run changed the archived fee vector")
    return first[2]


def read_groups(work):
    groups = {}
    for stage, score, size, *coefficients in read_csv(work / "first-clamped-groups.csv"):
        if stage != len(groups)+1 or score % 4 or len(coefficients) % 2:
            raise ValueError(f"unexpected marked group {stage}")
        groups[stage] = Group(score, size, tuple(coefficients[::2]), tuple(coefficients[1::2]))
    if groups[1].score != Z+4:
        raise ValueError("unexpected first marked group score")
    return groups


def validate_fees(work, groups):
    witnesses = read_csv(work / "first-clamped-witnesses.csv")
    if len(witnesses) != Y-Z:
        raise ValueError(f"unexpected fee vector length {len(witnesses)}")
    fees = []
    for expected, (k, stage, option, address, raw, fee) in enumerate(witnesses, Z):
        if k != expected or not 0 <= stage <= len(groups) or not 0 <= option < len(OFFSETS):
            raise ValueError(f"invalid fee witness at score {expected}")
        level = Z if stage == 0 else groups[stage].score
        if address != (k+4)//4*4+OFFSETS[option] or not k < address <= TOP:
            raise ValueError(f"invalid fee address at score {k}")
        if level > min(k, address, (2*ROW_HI-Y)//2) or fee != (max(0, raw)+Y-1)//Y:
            raise ValueError(f"fee witness at score {k} is not admissible")
        fees.append((k, fee))
    if fees != read_csv(work / "first-fees.csv"):
        raise ValueError("fee witness and archived fee do not match")
    return max(row[1] for row in witnesses)


def signed_limb(number):
    if not -(1 << (BITS-1)) <= number < (1 << (BITS-1)):
        raise ValueError(f"marked word does not fit a signed {BITS}-bit limb")
    return 2*number if number >= 0 else -2*number-1


def packed_word(cells, component):
    blocks = [0] * (max(cells)//LIMBS+1)
    for lane, data in cells.items():
        block, slot = divmod(lane, LIMBS)
        blocks[block] += signed_limb(data[component]) << (BITS*slot)
    words = ", ".join(hex(value) if value else "0" for value in blocks)
    return f"⟨#[{words}]⟩"


def emit_seed_checks(required):
    if required == list(range(required[0], required[0]+len(required))):
        lane, count = required[0], len(required)
        return (f"def seedLanes : List ℕ := List.range' {lane} {count}\n\n" +
                emit_range_checks(lane, count, SEED_CHUNK, "seedChecks hardBefore channelsBefore",
                                  "seedChecks_range_join", "seedTile", "seed_checked", "seedLanes"))
    definitions, proofs = [], []
    for index, start in enumerate(range(0, len(required), SEED_CHUNK)):
        name = f"seedLanes{index}"
        values = ", ".join(map(str, required[start:start+SEED_CHUNK]))
        definitions.append((name, f"private def {name} : List ℕ := [{values}]"))
        proof = f"seedTile{index}"
        proofs.append((proof, f"private theorem {proof} :\n"
                       f"    seedChecks hardBefore channelsBefore {name} = true := by decide +kernel"))
    names = " ++ ".join(name for name, _ in definitions)
    facts = ", ".join(proof for proof, _ in proofs)
    combine = (f"by\n  simp only [seedLanes, seedChecks_append, {facts}, Bool.true_and]"
               if len(proofs) > 1 else facts)
    return "\n\n".join(
        [code for _, code in definitions + proofs] +
        [f"def seedLanes : List ℕ := {names}",
         f"theorem seed_checked : seedChecks hardBefore channelsBefore seedLanes = true := {combine}"])


def emit_range_checks(lane, count, limit, check, join, label, checked, lanes):
    declarations = []

    def emit_part(start, size):
        tile = f"{label}{start}_{size}"
        if size <= limit:
            proof = "by decide +kernel"
        else:
            left = size//2
            right = size-left
            front = emit_part(start, left)
            back = emit_part(start+left, right)
            proof = (f"\n  {join} (start := {start}) (left := {left}) (right := {right})\n"
                     f"    {front} {back}")
        declarations.append(f"private theorem {tile} :\n    {check}\n"
                            f"      (List.range' {start} {size}) = true := {proof}")
        return tile

    final = emit_part(lane, count)
    declarations.append(f"theorem {checked} :\n    {check}\n"
                        f"      {lanes} = true := {final}")
    return "\n\n".join(declarations)


def emit_step_checks(lane, count):
    return (f"def firstLane : ℕ := {lane}\ndef tileCount : ℕ := {count}\n\n" +
            emit_range_checks(lane, count, STEP_CHUNK,
                              "stepChecks firstGroup hardBefore hardBefore hardAfter channelsBefore channelsAfter",
                              "stepChecks_range_join", "stepTile", "step_checked", "(List.range' firstLane tileCount)"))


def emit_quotes(work, targets):
    checks = []
    for k, stage, _, address, raw, fee in read_csv(work / "first-clamped-witnesses.csv"):
        if stage == 1 and address//4 in targets:
            read = f"clampedRootFee {Y} masterY D hardAfter.table channelsAfter.table {address} {k}"
            checks.append(f"theorem quote_{k}_raw : {read} = {raw} := by decide +kernel\n\n"
                          f"theorem quote_{k}_bound : {read} ≤ ({Y}:ℤ)*{fee} := by\n"
                          f"  rw [quote_{k}_raw]\n  decide +kernel")
    return "\n\n".join(checks)


def emit_first_replay():
    return """
def level (i : ℕ) : ℕ := if i = 0 then cutoff else firstGroup.score

def hardAt (i : ℕ) : Table := if i = 0 then hardBefore.table else hardAfter.table

def channelsAt (i : ℕ) : LegendreP2.Joint.Direct25.Channels :=
  if i = 0 then channelsBefore.table else channelsAfter.table

/-- All reachable stride-four cells through the first marked group. -/
theorem first_replay : ClampedReplayOn (fun s => 4 ∣ s) Q top masterY 1 D
    level (fun _ => firstGroup) hardAt channelsAt := by
  constructor
  · intro m s grid live count reachable up
    obtain ⟨lane, rfl⟩ := grid
    change (m+1)*2048 ≤ 4*lane at reachable
    change 4*lane ≤ 13639 at live
    have good : lane ∈ seedLanes := by
      rw [seedLanes, List.mem_range'_1]
      omega
    exact (seed_cell good count reachable up).le
  · apply ClampedStagesOn.single
    intro m s grid live count reachable up
    obtain ⟨lane, rfl⟩ := grid
    change (m+1)*2052 ≤ 4*lane at reachable
    change 4*lane ≤ 13639 at live
    have good : lane ∈ List.range' firstLane tileCount := by
      rw [List.mem_range'_1]
      unfold firstLane tileCount
      omega
    exact (step_cell good count reachable up).le
"""


def emit(work, groups, lane, count, output):
    cells = {0: {}, 1: {}}
    for stage, level, score, *record in read_csv(work / "first-clamped-cells.csv"):
        if stage not in cells or level != (Z if stage == 0 else groups[1].score):
            raise ValueError(f"unexpected marked cell stage {stage}")
        if score % 4 or len(record) != 6 or score//4 in cells[stage]:
            raise ValueError(f"invalid marked cell {stage}, {score}")
        cells[stage][score//4] = record
    full = set(range(TOP//4+1))
    if any(set(table) != full for table in cells.values()):
        raise ValueError("incomplete output from the instrumented trace")
    if not groups[1].score//4 <= lane or lane+count-1 > TOP//4:
        raise ValueError("the requested tile is outside the reachable first-stage addresses")
    targets = set(range(lane, lane+count))
    offsets = (0, groups[1].score//4, groups[1].score//2)
    complete = targets == set(range(groups[1].score//4, TOP//4+1))
    required = (list(range(Z//4, TOP//4+1)) if complete else
                sorted({slot+offset for slot in targets for offset in offsets if slot+offset in full}))
    data0 = {slot: cells[0][slot] for slot in required}
    data1 = {slot: cells[1][slot] for slot in targets}
    group = groups[1]
    lower = ", ".join(map(str, group.lower))
    upper = ", ".join(map(str, group.upper))
    before = [packed_word(data0, component) for component in range(6)]
    after = [packed_word(data1, component) for component in range(6)]
    namespace = "OppermannP2.HalfJoint.FirstClamped.Production"
    if output != LEAN_OUTPUT:
        namespace += "." + output.stem
    lean = f"""import OppermannP2.HalfJointFirstClamped

namespace {namespace}

open LegendreP2.FiniteSieve

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hardBefore : PackedHard := ⟨{before[0]}, {before[1]}⟩
def hardAfter : PackedHard := ⟨{after[0]}, {after[1]}⟩

def channelsBefore : PackedChannels := ⟨{", ".join(before[2:])}⟩
def channelsAfter : PackedChannels := ⟨{", ".join(after[2:])}⟩

def firstGroup : Group :=
  ⟨{group.score}, {group.size},
    fun j => (#[{lower}][j]?).getD 0, fun j => (#[{upper}][j]?).getD 0⟩

{emit_seed_checks(required)}

{emit_step_checks(lane, count)}

theorem seed_cell {{lane m : ℕ}} (onTile : lane ∈ seedLanes) (count : m ≤ 1)
    (reachable : (m+1)*cutoff ≤ 4*lane) (up : Bool) :
    let amount := clampedAmount masterY D m (4*lane)
    LegendreP2.Joint.linear (if up then amount else -amount)
      (hardBefore.table.pos (4*lane)) (hardBefore.table.neg (4*lane)) =
      channelsBefore.table m (4*lane) up :=
  seedChecks_eq seed_checked onTile count reachable up

theorem step_cell {{lane m : ℕ}} (onTile : lane ∈ List.range' firstLane tileCount)
    (count : m ≤ 1) (reachable : (m+1)*firstGroup.score ≤ 4*lane) (up : Bool) :
    clampedUpdateAt Q masterY top D firstGroup hardBefore.table hardBefore.table hardAfter.table
      channelsBefore.table m (4*lane) up = channelsAfter.table m (4*lane) up :=
  stepChecks_eq step_checked onTile count reachable up

{emit_quotes(work, targets)}
{emit_first_replay() if complete else ""}
end {namespace}
"""
    output.write_text(lean)
    print(f"Emitted {len(required)} seed and {count} updated lanes in {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--trace-dir", type=Path, help="archived source and wheel for a new run")
    source.add_argument("--replay-dir", type=Path, help="reuse an existing instrumented export")
    parser.add_argument("--lean-output", type=Path, default=LEAN_OUTPUT)
    parser.add_argument("--lane", type=int, default=1026)
    parser.add_argument("--count", type=int, default=8)
    args = parser.parse_args()
    if args.count < 1 or args.lane < 0:
        parser.error("the selected tile must be nonempty")
    if not args.lean_output.stem.isidentifier():
        parser.error("the Lean output filename must have an identifier as its stem")
    work = args.replay_dir
    if work is None:
        trace = args.trace_dir
        if trace is None:
            if not TRACE_POINTER.is_file():
                parser.error("supply --trace-dir with the archived first-row source and wheel")
            trace = Path(TRACE_POINTER.read_text().strip())
        work = Path(tempfile.mkdtemp(prefix="oppermann-first-clamped-"))
        print(f"First joint row numerical replay at {work}", flush=True)
        margin = export(trace.resolve(), work)
        print(f"Archived margin {margin}")
    groups = read_groups(work)
    last = validate_fees(work, groups)
    emit(work, groups, args.lane, args.count, args.lean_output)
    print(f"Last chosen stage {last}; verified {Y-Z} witness records")


if __name__ == "__main__":
    main()
