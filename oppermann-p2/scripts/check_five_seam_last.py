#!/usr/bin/env python3
"""Kernel-check the final limits for five-column row 38 on its saved candidate state."""

import argparse
import gzip
import json
from pathlib import Path

from check_five_packed import compile_lean, load_checkpoint


STAGE = 2246
BLOCK_SIZE = 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--tape", type=Path, required=True, help="candidate tape at stride two")
    parser.add_argument("--limits", type=Path, required=True, help="directory of original ceiling records")
    parser.add_argument("--memory", type=int, default=9000, help="Lean memory in MiB")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    checkpoint = output / f"checkpoint-{STAGE}.bin"
    reader = gzip.open if args.tape.suffix == ".gz" else open
    with reader(args.tape, "rb") as tape:
        load_checkpoint(tape, STAGE, BLOCK_SIZE, checkpoint)
    path = (args.limits / f"{STAGE}.bin").resolve(strict=True)
    source = output / f"ObservedAt{STAGE}.lean"
    source.write_text(f"""import OppermannP2.HalfTerminalFiveReplayCheck
import OppermannP2.HalfTerminalFiveLimitsRead

open OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FivePackedReplay.ObservedAt{STAGE}

private def proposed : PackedState := fiveCheckpoint% {json.dumps(str(checkpoint), ensure_ascii=False)}
def caps : Limits := fiveLimits% {json.dumps(str(path), ensure_ascii=False)}

theorem checked : caps.check proposed = true := by decide +kernel

#print axioms checked

end FivePackedReplay.ObservedAt{STAGE}
""")
    compile_lean(source, output, args.memory)
    print(f"Kernel checked terminal observation {STAGE} on a separate candidate constant.")


if __name__ == "__main__":
    main()
