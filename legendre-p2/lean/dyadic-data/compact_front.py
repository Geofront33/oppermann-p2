"""Generate a height's marked-bin certificates, dropping proven one-unit prefixes."""
import argparse
import struct
import subprocess
import tempfile
from pathlib import Path

HEADER = struct.Struct("<HHQ")


def compact(rows, raw, output):
    total = 0
    omitted = 0
    with output.open("wb") as stream:
        for line in rows.read_text().splitlines():
            a, i, level, offset, size, _, _, _, _, _, fee, _ = map(int, line.split())
            if offset != total or size != (level + 3) // 4 - 2:
                raise ValueError("Unexpected rectangle shape")
            stop = min(size, max(0, a // 8 + 1 - (i + 22)))
            # The theorem charges one unit throughout the omitted portion.
            # Verify that substitution preserves the native proposed upper budget.
            for r in range(stop):
                if int.from_bytes(raw[16*(offset+r)+6:16*(offset+r)+14], "little") < 1:
                    raise ValueError("Omitted rectangle contributed less than one unit")
            stream.write(HEADER.pack(level, size-stop, fee))
            stream.write(raw[16*(offset+stop):16*(offset+size)])
            omitted += stop
            total += size
    if 16 * total != len(raw):
        raise ValueError("Trailing rectangle data")
    return total, omitted


def generate(executable, height, dest):
    z = (404 * height + 500) // 1000
    y = (1959 * height + 500) // 1000
    params = [str(height), str(z//4), str((y+3)//4-21)]
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        levels, cells, rows, model = (work / s for s in ("levels", "cells", "rows", "model"))
        with levels.open("w") as out:
            subprocess.run([executable, "--mark-candidates", *params], stdout=out, check=True)
        subprocess.run([executable, "--mark-trace", *params, levels, cells, rows, model], check=True)
        width = max(1148, 2 * height + 22)
        model_data = model.read_bytes()
        if len(model_data) != width * 14 * 8:
            raise ValueError("Unexpected model width")
        return compact(rows, cells.read_bytes(), dest / f"front-{height}.bin")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--first", type=int, required=True)
    parser.add_argument("--stop", type=int, required=True)
    parser.add_argument("--dest", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if not 524 <= args.first < args.stop <= 956:
        parser.error("expected a nonempty subrange of [524,956)")
    for h in range(args.first, args.stop):
        total, omitted = generate(args.executable.resolve(), h, args.dest)
        print(h, total, omitted, total-omitted, flush=True)
