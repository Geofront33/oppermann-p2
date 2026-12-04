"""Propose re-priced D9 markers at the archived levels using the existing wide profiles."""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, build_programs
from check_second_d9_weighted_cells import NORM, Q, ceil, choices, fraction, product, rectangle

PROJECT = Path(__file__).resolve().parent


def weighted_mass(a, b, y, *, local_root=False, schoenfeld_tail=False):
    d = b - a
    floor_log = 69 * a // 1600
    upper = ceil(Q * d, a) - Q * d**2 // (2 * a**2)
    if local_root:
        error = ceil(2 * Q, (1 << 23) * floor_log)
    else:
        error = ceil((4 if schoenfeld_tail else 650) * Q, floor_log**5)
    upper += ceil(Q * d**3, 3 * a**3) + error
    return min(product(fraction(4 * y - a, 4 * y), upper), upper - Q * d // (4 * y))


def replay(work, archive, height, *, cutoff=None, max_level=None, local_root=False,
           sieve_score=None, level_radius=0, schoenfeld_tail=False):
    if height < 1972:
        choice_file = "dyadic-deficit-levels.txt"
    elif height < 1982:
        choice_file = "dyadic-location-levels.txt"
    else:
        choice_file = "dyadic-profile-levels.txt"
    lines = (PROJECT / "data" / choice_file).read_text().splitlines()
    anchor = max(height, 1956)
    row = next(tuple(map(int, line.split())) for line in lines if line.startswith(f"{anchor} "))
    _, archived_z, archived_y, penalty, focus = row[:5]
    a = height
    z = archived_z if sieve_score is None else sieve_score
    if z != 190:
        raise ValueError("this checker uses the certified score-190 Rosser tables")
    y = archived_y - (anchor-height) if cutoff is None else cutoff
    if y < 4 * 218:
        raise ValueError("the weight cutoff must include all 171 analytic columns")
    source = build_programs(work, archive, ())
    binary = work / "reprice_columns"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                    "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
                    "-I", source, PROJECT / "d9_reprice_columns.cpp", "-o", binary], check=True)
    levels = row[5:5 + 171]
    if max_level is not None:
        levels = tuple(min(level, max_level) for level in levels)
    control = " ".join(map(str, (a, z, y, penalty, focus, *levels))) + "\n"
    proposal = subprocess.check_output([binary, str(level_radius), str(max_level or 832)],
                                       input=control, text=True)
    rows, cells = [], []
    selected = {}
    trial = []
    for line in proposal.splitlines():
        kind, *raw = line.split()
        i, *numbers = map(int, raw)
        if kind == "cell":
            r, rho, method, lag = numbers
            possible = choices(i, r, method, lag)
            winner = min((rectangle(i, r, rho, m, j, a) for m, j in possible),
                         key=lambda cell: (cell[-1], cell[1], cell[2]))
            trial.append(("cell", i, r, *winner))
            cells.append((r, winner[-1]))
        else:
            level, end, early, relative = numbers
            if [r for r, _ in cells] != list(range(early, end)):
                raise ValueError(f"nonconsecutive cells in column {i}")
            lo = max(z, 4 * i)
            weight = fraction(y - lo, y)
            cost = early * product(NORM, 1) + sum(product(NORM, w) for _, w in cells)
            spatial = product(weight, cost)
            mass = weighted_mass(4 * lo, min(4 * y, 16 * (i + 1)), y,
                                 local_root=local_root and i <= 62,
                                 schoenfeld_tail=schoenfeld_tail and 63 <= i)
            harmonic = product(mass, Q + relative)
            trial.append(("column", i, level, end, early, harmonic, spatial))
            budget = harmonic + spatial, level
            if i not in selected or budget < selected[i][0]:
                selected[i] = budget, (harmonic, spatial), trial
            trial = []
            cells.clear()
    if list(sorted(selected)) != list(range(47, 218)) or cells or trial:
        raise ValueError("incomplete marker prefix")
    scores = []
    for i in range(47, 218):
        _, score, trace = selected[i]
        scores.append(score)
        rows.extend(trace)
    return "\n".join("\t".join(map(str, row)) for row in rows) + "\n", scores


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int, choices=(*range(1948, 1956), *range(1959, 2210)))
    parser.add_argument("--sieve-score", type=int, help="reuse the score-190 Rosser tables")
    parser.add_argument("--cutoff", type=int, help="upper marked score Y (defaults to the archived value)")
    parser.add_argument("--max-level", type=int, help="cap archived Rosser levels")
    parser.add_argument("--level-radius", type=int, default=0,
                        help="search this neighborhood of each archived level in increments of four")
    parser.add_argument("--local-root", action="store_true",
                        help="use the finite signed Chebyshev bound for marker bits 47 through 62")
    parser.add_argument("--schoenfeld-tail", action="store_true",
                        help="use the explicit square-root estimate for marker bits 63 and higher")
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-d9-reprice-") as temp:
        result, costs = replay(Path(temp), args.archive.resolve(), args.height,
                               cutoff=args.cutoff, max_level=args.max_level, local_root=args.local_root,
                               sieve_score=args.sieve_score, level_radius=args.level_radius,
                               schoenfeld_tail=args.schoenfeld_tail)
    if args.output:
        args.output.write_text(result)
    h, s = map(sum, zip(*costs))
    print(f"{args.height}: harmonic {h}, spatial {s}, analytic prefix {h+s}")
