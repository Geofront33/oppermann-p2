"""Regenerate and audit the selected orders of the first adaptive D9 marked column.

A run (v, sign, lo, hi, order) supplies that order on lo <= level < hi.
Sign 0 is lower and 1 upper. Order -1 is the zero lower polynomial.
The packet's zero first coefficient makes an identity score consume no order.
The two raw deficit profiles have weights 1/2 and 1 respectively. All profiles
are in units 2^43; the directed error is given both at 2^48 and at 2^43.
"""

import argparse
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_coarse import PATCH

PROJECT = Path(__file__).resolve().parent
TRACE = PROJECT / "data" / "first-adaptive-trace.tsv"
DENSE = PROJECT / "data" / "first-adaptive-dense.tsv"
EXTRA = PROJECT / "data" / "second-adaptive-extra.tsv"
PILOT = PROJECT / "data" / "first-adaptive-pilot.tsv"
SCORE4 = PROJECT / "data" / "first-adaptive-score4.tsv"
CELL = (1956, 190, 955, 22, 16, 1, 828)
SECOND_LEVEL = 832
CHECKPOINT_STRIDE = 8


def source_row():
    rows = (PROJECT / "data" / "dyadic-deficit-levels.txt").read_text().splitlines()
    row = next(row for row in rows if row.split()[0] == str(CELL[0]))
    a, z, y, penalty, focus, *levels = map(int, row.split())
    if (a, z, y, penalty, focus, 1, levels[0]) != CELL or levels[1] != SECOND_LEVEL:
        raise ValueError("the first two archived adaptive columns changed")
    return row, levels[0]


def replay(work, archive, *, intermediate_checkpoints=False):
    row, level = source_row()
    source = build_programs(work, archive, ())
    shutil.copyfile(PROJECT / "dyadic_marked_bins.cpp", source / "dyadic_marked_bins.cpp")
    for patch in (PATCH, PROJECT / "dyadic-weighted.patch"):
        with patch.open("rb") as stream:
            subprocess.run(["patch", "-s", "-f", "-F", "0", "-p1"], stdin=stream,
                           cwd=source, check=True)

    cxx = os.environ.get("CXX", "c++")
    flags = [cxx, "-std=c++20", "-O3", "-fsanitize=signed-integer-overflow",
             "-fno-sanitize-recover=signed-integer-overflow", "-I", source]
    trace_exe = work / "trace"
    subprocess.run([*flags, PROJECT / "first_adaptive_trace.cpp", "-o", trace_exe], check=True)
    words = " ".join([*row.split()[:5], str(level)]) + "\n"
    trace = subprocess.check_output([trace_exe], input=words, text=True)
    dense = subprocess.check_output([trace_exe, "dense", str(CHECKPOINT_STRIDE)], input=words, text=True)
    wide_words = " ".join([*row.split()[:5], str(SECOND_LEVEL)]) + "\n"
    wide = subprocess.check_output([trace_exe, "dense", "0"], input=wide_words, text=True)
    pilot = subprocess.check_output([trace_exe, "pilot"], input=words, text=True)
    intermediate = None
    if intermediate_checkpoints:
        stages = subprocess.check_output([trace_exe, "dense", "1"], input=words, text=True)
        intermediate = extract_intermediate(stages, dense)

    marked_exe = work / "marked"
    subprocess.run([*flags, "-DOP_WEIGHTED_SUPPORT", PROJECT / "dyadic_adaptive_bins.cpp",
                    "-o", marked_exe], check=True)
    marked = subprocess.check_output([marked_exe], input=row + "\n", text=True).split()
    model, rectangle = map(int, marked[5].split(":"))
    return trace + f"marked\t{model}\t{rectangle}\n", dense, wide, pilot, intermediate


def extract_intermediate(stages, dense):
    """Keep only literal C++ checkpoints and compare the shared archived scores."""
    checkpoints = {}
    _, top, _, _, _, _, level = CELL
    for row in stages.splitlines():
        tag, *fields = row.split("\t")
        if tag != "checkpoint":
            continue
        v, sign, *words = fields
        key = int(v), int(sign)
        if len(words) != level + 1 or key in checkpoints:
            raise ValueError(f"invalid intermediate checkpoint at {key}")
        checkpoints[key] = row
    if list(checkpoints) != [(v, sign) for v in range(1, top + 1) for sign in (0, 1)]:
        raise ValueError("wrong intermediate score sequence")
    if not {row for row in dense.splitlines() if row.startswith("checkpoint\t")} <= set(checkpoints.values()):
        raise ValueError("intermediate words disagree with the archived score checkpoints")
    return "\n".join(checkpoints.values()) + "\n"


def audit(trace):
    notes = {}
    _, top, _, _, _, direction, target = CELL
    choices = [{} for _ in range(top + 1)]
    run_count = 0
    for row in trace.splitlines():
        tag, *words = row.split("\t")
        numbers = tuple(map(int, words))
        if tag != "run":
            if tag in notes:
                raise ValueError(f"duplicate metadata {tag}")
            notes[tag] = numbers
            continue
        run_count += 1
        v, sign, lo, hi, order = numbers
        if not (0 < v <= top and sign in (0, 1) and 0 <= lo < hi <= target + 1):
            raise ValueError(f"invalid run coordinates {numbers}")
        if not ((order == -1 and sign == 0)
                or (0 <= order < 18 and order * v <= lo and (order + 1) % 2 == sign)):
            raise ValueError(f"illegal order {numbers}")
        for j in range(lo, hi):
            key = sign, j
            if key in choices[v]:
                raise ValueError(f"overlapping runs at {(v, sign, j)}")
            choices[v][key] = order

    needed = {(direction, target)}
    total = identities = zeros = greatest = 0
    identity_scores = set(notes["identity_scores"])
    for v in range(top, 0, -1):
        total += len(needed)
        if v in identity_scores:
            if choices[v]:
                raise ValueError(f"superfluous orders at identity score {v}")
            identities += len(needed)
            continue
        if choices[v].keys() != needed:
            raise ValueError(f"reachable state mismatch at score {v}")
        previous = set()
        for (sign, j), order in choices[v].items():
            greatest = max(greatest, order)
            zeros += order == -1
            previous.update(((sign + t) % 2, j - t * v) for t in range(order + 1))
        needed = previous
    if notes["cell"] != CELL or notes["audit"] != (total, identities, zeros, len(needed), greatest):
        raise ValueError("reachability totals disagree")
    error, reduced = notes["error"]
    if (error + 31) // 32 != reduced:
        raise ValueError("incorrect conversion of error word")
    ordinary, half, one, density = (notes[key] for key in ("ordinary", "deficit_half",
                                                          "deficit_one", "density"))
    if not all(len(values) == 15 for values in (ordinary, half, one, density)):
        raise ValueError("wrong number of profile words")
    if density != tuple(min(a, b << (2 * k), c << (4 * k))
                        for k, (a, b, c) in enumerate(zip(ordinary, half, one), 1)):
        raise ValueError("incorrect combination of the three density bounds")
    return notes, run_count, choices


def decimal_words(text, width, top, identity_scores):
    """Check the dense orders and convert their 5-bit level words to decimal."""
    lines = []
    orders = {}
    terminal = {}
    for row in text.splitlines():
        tag, *fields = row.split("\t")
        if tag == "dense":
            if tuple(map(int, fields)) != (top, width, CELL[3], CELL[4]):
                raise ValueError("unexpected dense metadata")
            lines.append(row)
            continue
        if tag == "checkpoint":
            v, sign, *words = map(int, fields)
            if not (0 < v <= top and sign in (0, 1) and len(words) == width):
                raise ValueError("invalid checkpoint coordinates")
            if v == top:
                terminal[sign] = words
            lines.append(row)
            continue
        if tag != "orders":
            raise ValueError(f"unexpected row tag {tag}")
        score, low, high = fields
        v = int(score)
        if not (0 < v <= top and len(low) == len(high) == width and v not in orders):
            raise ValueError(f"invalid order words at {v}")
        decoded = tuple(tuple(int(digit, 32) for digit in word) for word in (low, high))
        for sign, digits in enumerate(decoded):
            for j, digit in enumerate(digits):
                order = digit - 1
                if v in identity_scores:
                    legal = digit == 0
                else:
                    legal = (order == -1 and sign == 0) or (
                        0 <= order < 18 and order * v <= j and (order + 1) % 2 == sign
                    )
                if not legal:
                    raise ValueError(f"illegal dense order at {(v, sign, j)}")
        orders[v] = decoded
        lines.append(f"orders\t{v}\t{int(low[::-1], 32)}\t{int(high[::-1], 32)}")
    if sorted(orders) != list(range(1, top + 1)) or set(terminal) != {0, 1}:
        raise ValueError("missing stages or terminal checkpoint")
    return "\n".join(lines) + "\n", orders, terminal


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--write", action="store_true", help="write the generated TSV")
    parser.add_argument("--fine-checkpoints", type=Path,
                        help="also write temporary literal checkpoints after every score")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-adaptive-first-") as work:
        trace, dense, wide, pilot, intermediate = replay(
            Path(work), args.archive.resolve(), intermediate_checkpoints=args.fine_checkpoints is not None
        )
    notes, runs, sparse = audit(trace)
    top, level = CELL[1], CELL[-1]
    identity_scores = set(notes["identity_scores"])
    dense, choices, terminal = decimal_words(dense, level + 1, top, identity_scores)
    _, wide_choices, wide_terminal = decimal_words(wide, SECOND_LEVEL + 1, top, identity_scores)
    pilot, pilot_choices, _ = decimal_words(pilot, 32, 12, identity_scores)
    if terminal[1][level] != notes["error"][0]:
        raise ValueError("dense and sparse terminal error words differ")
    if any(choices[v][sign][j] != order + 1
           for v in range(1, top + 1) for (sign, j), order in sparse[v].items()):
        raise ValueError("dense and sparse orders differ on the reached states")
    if any(tuple(word[:32] for word in choices[v]) != pilot_choices[v]
           for v in pilot_choices):
        raise ValueError("pilot and full choices differ")
    if any(tuple(word[:level + 1] for word in wide_choices[v]) != choices[v] for v in choices):
        raise ValueError("second column changed a previously checked order")
    if any(words[:level + 1] != terminal[sign] for sign, words in wide_terminal.items()):
        raise ValueError("second column changed a previously checked terminal error")
    if wide_terminal[1][SECOND_LEVEL] != 2100030912619:
        raise ValueError("wrong second-column terminal error")
    extra = "\n".join(
        "extra\t" + "\t".join(map(str, [v] + [
            sum(tag << (5*j) for j, tag in enumerate(lane[level + 1:]))
            for lane in wide_choices[v]
        ]))
        for v in range(1, top + 1)
    ) + "\n"
    for path, result in ((TRACE, trace), (DENSE, dense), (PILOT, pilot), (EXTRA, extra)):
        if args.write:
            path.write_text(result, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != result:
            raise SystemExit(f"{path.name} does not match the exact replay")
    if args.fine_checkpoints is not None:
        args.fine_checkpoints.write_text(intermediate, encoding="utf-8")
        score4 = "".join(row for row in intermediate.splitlines(keepends=True)
                         if row.startswith(("checkpoint\t3\t", "checkpoint\t4\t")))
        if args.write:
            SCORE4.write_text(score4, encoding="utf-8")
        elif SCORE4.read_text(encoding="utf-8") != score4:
            raise SystemExit(f"{SCORE4.name} does not match the exact replay")
    print(f"Certified replay structure: {runs} runs, {notes['audit'][0]} reachable nonseed states.")
    print("Terminal error words:", *notes["error"])
    print("Marked harmonic and rectangle words:", *notes["marked"])
