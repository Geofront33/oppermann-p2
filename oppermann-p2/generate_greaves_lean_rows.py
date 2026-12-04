"""Generate candidate Lean data for Greaves rows from the journal archive.

The generator only proposes fixed-point numerators and packed words. Run
check_greaves_lean.py to verify them in the Lean kernel.
"""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import tempfile


PROJECT = Path(__file__).resolve().parent
ARCHIVE = PROJECT.parent / "legendre-p2-journal/numerical-verification.tar.gz"
SCALE = 2**43
BANK_END = 2816
PACKET_SIZE = 256


@dataclass(frozen=True)
class Row:
    name: str
    lo: int
    groups: int
    bits: int = 9
    initial_bridge: bool = False

    @property
    def hi(self):
        return self.lo + 128

    @property
    def start(self):
        return 128 * self.bits

    @property
    def packet_count(self):
        return (self.lo - self.start + PACKET_SIZE - 1) // PACKET_SIZE

    @property
    def module(self):
        return f"HalfGreaves{self.name}"

    @property
    def namespace(self):
        return f"OppermannP2.HalfGreaves.Reduced.{self.name}"


ROWS = {
    3: Row("Third", 7296, 5),
    4: Row("Fourth", 7424, 7),
    5: Row("Fifth", 7552, 7),
    6: Row("Sixth", 7680, 8),
    7: Row("Seventh", 7808, 2, bits=12),
    8: Row("Eighth", 7936, 2, bits=12),
    9: Row("Ninth", 8064, 3, bits=12),
    10: Row("Tenth", 8192, 3, bits=12),
    11: Row("Eleventh", 8320, 4, bits=12),
    12: Row("Twelfth", 8448, 4, bits=12),
    13: Row("Thirteenth", 8576, 4, bits=12),
    14: Row("Fourteenth", 8704, 5, bits=12),
    15: Row("Fifteenth", 8832, 5, bits=12),
    16: Row("Sixteenth", 8960, 6, bits=12),
    17: Row("Seventeenth", 9088, 8, bits=12),
}

# Four exact soft groups suffice between the checked initial range and row 1.
INITIAL_BRIDGE = tuple(Row(f"Initial{power}", 128*power, 4, initial_bridge=True)
                       for power in range(39, 55))


def ceiling(num, den):
    return (num + den - 1) // den


def build_candidate_program(work, archive, *, group_width=128, packet_width=256, packed=True):
    subprocess.run(
        ["tar", "-xf", str(archive), "-C", str(work), "numerical-verification/finite"],
        check=True,
    )
    finite = work / "numerical-verification/finite"
    with (PROJECT / "greaves-half.patch").open("rb") as patch:
        subprocess.run(["patch", "-s", "-f", "-F", "0", "greaves.cpp"],
                       cwd=finite, stdin=patch, check=True)
    source = finite / "greaves.cpp"
    code = source.read_text()
    replacements = [
        ("start < 7040", f"start < {INITIAL_BRIDGE[0].lo}"),
        ("if (argc != 4)", "if (argc != 5)"),
        ("const int bits = std::stoi(argv[3]);",
         "const int bits = std::stoi(argv[3]);\n  const int soft_limit = std::stoi(argv[4]);"),
        ("score<=Z?4:32", f"score<=Z?4:{group_width}"),
        ("s<=Z?4:32", f"s<=Z?4:{group_width}"),
        ("l+=32)", f"l+={packet_width})"),
        ("std::min(l+32,Y)", f"std::min(l+{packet_width},Y)"),
        ("groups[j].score<=cutoff", "groups[j].score<=std::min(cutoff,soft_limit)"),
        ("  const i64 marks=mark_sum", """  std::cout << "prices ";
  for (auto w: cost) std::cout << w << " ";
  std::cout << '\\n';
  std::cout << "masses ";
  for (int j=Z; j<analytic_begin; ++j) std::cout << fees[j] << " ";
  std::cout << '\\n';
  const i64 marks=mark_sum"""),
    ]
    if packed:
        replacements.append(("    for(int k=l;k<r;++k)",
                             f'''    std::cout << "packet " << (l-Z)/{packet_width} << " ";
    for (size_t i=0; i<pp.size(); ++i) std::cout << pp[i] << " " << -nn[i] << " ";
    std::cout << '\\n';
    for(int k=l;k<r;++k)'''))
    for old, new in replacements:
        if code.count(old) != 1:
            raise ValueError(f"archive no longer matches expected declaration {old!r}")
        code = code.replace(old, new)
    source.write_text(code)
    program = work / "candidate"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
         "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
         str(source), "-o", str(program)],
        check=True,
    )
    return program


def candidates(program, row, *, group_width=128):
    result = subprocess.run(
        [str(program), str(row.lo), str(row.hi), str(row.bits), str(row.start+group_width*row.groups)],
        check=True, text=True, stdout=subprocess.PIPE,
    )
    states = {}
    readings = {}
    for line in result.stdout.splitlines():
        words = line.split()
        if words[0] == "packet":
            pos = int(words[1])
            cells = list(map(int, words[2:]))
            if len(cells) % 2 or not all(0 <= w < 2**160 for w in cells):
                raise ValueError("invalid packed lane")
            states[pos] = tuple(
                hex(sum(w << (160*i) for i, w in enumerate(cells[j::2])))
                for j in (0, 1)
            )
        elif words[0] in ("prices", "masses"):
            readings[words[0]] = list(map(int, words[1:]))
        elif words[0] == "span":
            if list(map(int, words[1:3])) != [row.lo, row.hi]:
                raise ValueError("wrong row returned by candidate program")
            readings.update({k: int(v) for k, v in zip(words[3::2], words[4::2])})
            print(line, flush=True)
    if len(readings["prices"]) != row.lo - row.start or len(readings["masses"]) != BANK_END-row.start:
        raise ValueError("unexpected marked-price or prime-mass length")
    return states, readings


def write_module(path, row, imports, contents, recursion=20000):
    module = PROJECT / "OppermannP2" / f"{path}.lean"
    source = "".join(f"import OppermannP2.{name}\n" for name in imports)
    source += f"""
namespace {row.namespace}

set_option Elab.async false
set_option maxRecDepth {recursion}
set_option exponentiation.threshold 100000

{contents}
end {row.namespace}
"""
    module.write_text(source)


def packet_modules(row, states):
    params = f"{row.module}Params"
    valid = "ValidLow" if row.initial_bridge else "Valid"
    write_module(params, row, ["HalfGreavesReducedWords"], f"""
def row : Row := ⟨{row.lo},{row.hi},{row.bits},{row.groups}⟩

theorem valid : {valid} row := by constructor <;> decide
""")
    ordered = sorted(states.items())
    modules = []
    for index in range(0, len(ordered), 4):
        module = f"{row.module}Packets{index//4}"
        constructs = ["open LegendreP2.FiniteSieve.Packed (Pair)\n"]
        for packet, (upper, lower) in ordered[index:index+4]:
            constructs.append(f"""
noncomputable def state{packet} : Pair :=
  ⟨{upper},
   {lower}⟩

set_option maxHeartbeats 0 in
theorem checked{packet} : packedRun row {packet} = some state{packet} := by rfl
""")
        write_module(module, row, [params], "".join(constructs), recursion=100000)
        modules.append(module)

    state = ["open LegendreP2.FiniteSieve.Packed (Pair)\n",
             "noncomputable def packetState : ℕ → Pair\n"]
    state.extend(f"  | {packet} => state{packet}\n" for packet in states)
    state.append("  | j => source row j\n")
    for packet in range(row.packet_count):
        if packet not in states:
            state.append(f"""
private theorem empty{packet} : packedRun row {packet} = some (packetState {packet}) := by
  have e : used row {packet} = 0 := by decide
  unfold packedRun
  rw [e]
  rfl
""")
    state.append(f"""
theorem packetTrace (j : ℕ) (hj : j < packetCount row) : packedRun row j = some (packetState j) := by
  change j < {row.packet_count} at hj
  interval_cases j
""")
    for packet in range(row.packet_count):
        name = f"checked{packet}" if packet in states else f"empty{packet}"
        state.append(f"  · exact {name}\n")
    state.append("\nnoncomputable def rowCost := cost row packetState\n")
    write_module(f"{row.module}Data", row, modules or [params], "".join(state))


def low_chunks(row, prices, masses):
    words = [ceiling(price * mass, SCALE) for price, mass in zip(prices, masses)]
    chunks = []
    subtotal = 0
    for start in range(0, len(words), 64):
        count = min(64, len(words)-start)
        part = sum(words[start:start+count])
        leaf = f"""
set_option maxHeartbeats 0 in
private theorem low{start} : lowPart rowCost {row.start} {start} {count} = {part} := by decide +kernel
"""
        join = f"low0" if start == 0 else (
            f"@joinLow rowCost {row.start} 0 {start} {count} {subtotal} {part} "
            f"throughLow{start} low{start}"
        )
        subtotal += part
        chunks.append(leaf+f"""
theorem throughLow{start+count} : lowPart rowCost {row.start} 0 {start+count} = {subtotal} :=
  {join}
""")
    return subtotal, chunks


def high_chunks(row, prices, *, proof=None):
    start = BANK_END-row.start
    tail = prices[start:]
    chunks = []
    maximum, total = 0, 0
    for upper in range(len(tail), 0, -128):
        lower = max(0, upper-128)
        count = upper-lower
        old = (maximum, total)
        for index in range(upper-1, lower-1, -1):
            maximum = max(maximum, tail[index])
            total += ceiling(maximum, BANK_END+index)
        state = (maximum, total)
        checked = proof(lower, count, old, state) if proof else "by decide +kernel"
        leaf = f"""
set_option maxHeartbeats 0 in
private theorem high{lower} : highAcc rowCost {lower} {count} {old} = {state} := {checked}
"""
        join = f"high{lower}" if upper == len(tail) else (
            f"@joinHigh rowCost {lower} {count} {len(tail)-upper} (0,0) {old} {state} "
            f"throughHigh{upper} high{lower}"
        )
        chunks.append(leaf+f"""
theorem throughHigh{lower} : highAcc rowCost {lower} {len(tail)-lower} (0,0) = {state} :=
  {join}
""")
    return total+ceiling(400000*maximum, (69*22)**3), chunks


def write_chunks(row, label, chunks):
    imports = [f"{row.module}Data", "HalfGreavesReducedArithmetic"]
    for index in range(0, len(chunks), 4):
        module = f"{row.module}{label}{index//4}"
        write_module(module, row, imports, "".join(chunks[index:index+4]))
        imports = [module]
    return imports[0]


def write_totals(row, data):
    low, left = low_chunks(row, data["prices"], data["masses"])
    high, right = high_chunks(row, data["prices"])
    base, marks, squares, margin = (data[x] for x in ("base", "marks", "squares", "net"))
    if low+high != marks or base*(row.lo-256)//row.lo-marks-squares != margin or margin <= 0:
        raise ValueError("candidate totals disagree")
    first = row.lo // 128
    last = first + 1
    witness = "witness_low" if row.initial_bridge else "witness"
    left_module = write_chunks(row, "Low", left)
    right_module = write_chunks(row, "High", right)
    write_module(f"{row.module}Totals", row, [left_module, right_module], f"""
open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem base_word : baseWord row.lo row.bits = {base} := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = {marks} :=
  (markWord rowCost (Z row) (Y row) throughLow{BANK_END-row.start} throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = {squares} := by decide +kernel

theorem net_word :
    (({base}*(Y row-256)/Y row:ℕ):ℤ) - {marks} -
      squareWords row.lo row.hi row.bits Grid.Q = {margin} := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

/-- Both open Oppermann halves in the original integer parameter. -/
theorem explicit (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (lower : 2^{first}-1 ≤ n) (upper : n ≤ 2^{last}-1) : HoldsAt n := by
  have lower' : 2^{first} ≤ n+1 := by omega
  have upper' : n+1 ≤ 2^{last} := by omega
  refine {witness} valid theta root ?_ packetState packetTrace positive
  constructor
  · change 2^({first}*128) ≤ (n+1)^128
    rw [pow_mul]
    exact Nat.pow_le_pow_left lower' 128
  · change (n+1)^128 ≤ 2^({last}*128)
    rw [pow_mul]
    exact Nat.pow_le_pow_left upper' 128
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="*", type=int)
    parser.add_argument("--initial-bridge", action="store_true",
                        help="generate the sixteen rows from 2^39 through 2^55")
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    if args.initial_bridge == bool(args.rows):
        parser.error("select row numbers or --initial-bridge")
    if any(index not in ROWS for index in args.rows):
        parser.error("row numbers must be between 3 and 17")
    rows = INITIAL_BRIDGE if args.initial_bridge else (ROWS[index] for index in args.rows)
    with tempfile.TemporaryDirectory(prefix="oppermann-greaves-candidate-") as directory:
        program = build_candidate_program(Path(directory), args.archive.resolve())
        for row in rows:
            states, data = candidates(program, row)
            packet_modules(row, states)
            write_totals(row, data)


if __name__ == "__main__":
    main()
