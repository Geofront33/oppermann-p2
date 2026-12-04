"""Print the front-block rectangle totals for each of the 540 paper rows."""
import argparse
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path


def survey(executable, directory, height):
    cutoff = (404 * height + 500) // 1000
    mark_limit = (1959 * height + 500) // 1000
    first = cutoff // 4
    stop = (mark_limit + 3) // 4 - 21
    params = [str(height), str(first), str(stop)]
    levels = directory / "levels"
    with levels.open("w") as output:
        subprocess.run([executable, "--mark-candidates", *params], stdout=output, check=True)
    traces = directory / "rectangles.rows"
    subprocess.run(
        [executable, "--mark-trace", *params, levels, directory / "rectangles.bin", traces, directory / "model.bin"],
        check=True,
    )
    rows = defaultdict(list)
    for line in traces.read_text().splitlines():
        fields = [int(word) for word in line.split()]
        rows[fields[0]].append(fields)
    for score, entries in sorted(rows.items()):
        print(
            score, cutoff, mark_limit, len(entries), sum(e[4] for e in entries),
            min(e[2] for e in entries), max(e[2] for e in entries),
            sum(e[-2] for e in entries), max(e[-2] - e[-1] for e in entries), flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--first", type=int, default=524)
    parser.add_argument("--stop", type=int, default=956)
    args = parser.parse_args()
    if not 524 <= args.first < args.stop <= 956:
        parser.error("height range must be a nonempty subrange of [524, 956)")
    with tempfile.TemporaryDirectory() as work:
        for height in range(args.first, args.stop):
            survey(args.executable.resolve(), Path(work), height)
