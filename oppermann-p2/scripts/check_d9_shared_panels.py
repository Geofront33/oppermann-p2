#!/usr/bin/env python3
"""Compare the compact cofactor panels with suffixes of two later panels."""

import argparse
from array import array
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

import check_d9_compact_cell as compact


def word_bytes(words):
    packed = array('Q', words)
    if sys.byteorder != 'little':
        packed.byteswap()
    return packed.tobytes()


def sha256(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def replay(bands):
    input_paths = [band / 'summary.json' for band in bands]
    summaries = [json.loads(path.read_text()) for path in input_paths]
    cutoff = min(summary['cutoff'] for summary in summaries)
    anchors = sorted({height for summary in summaries for height in summary['panel_heights']})
    latest = [max(a for a in anchors if a % 2 == parity) for parity in range(2)]
    width_cap = 2 * compact.MASTER + 49
    matches = []
    with TemporaryDirectory(prefix='oppermann-d9-shared-panels-') as temp:
        work = Path(temp)
        archive = compact.build_programs(work, compact.ARCHIVE, ('wheel_corners',))
        program = compact.physical_program(work, archive)

        def panel(anchor):
            return compact.physical_rows(work, program, anchor, cutoff, width_cap=width_cap)

        shared = [panel(anchor) for anchor in latest]
        for anchor in anchors:
            parity = anchor % 2
            if anchor == latest[parity]:
                continue
            width, words = panel(anchor)
            shared_width, shared_words = shared[parity]
            shift = 2 * (latest[parity] - anchor)
            lanes = 2 * (compact.TOP - cutoff + 1)
            if shared_width - shift != width or len(words) != lanes * width:
                raise ValueError(f'Panel dimensions disagree at height {anchor}')
            suffix = tuple(shared_words[lane * shared_width + shift + k]
                           for lane in range(lanes) for k in range(width))
            if words != suffix:
                raise ValueError(f'Shared suffix differs at height {anchor}')
            matches.append(dict(anchor=anchor, shared_anchor=latest[parity], width=width,
                                shared_width=shared_width, shift=shift, words=len(words),
                                sha256=hashlib.sha256(word_bytes(words)).hexdigest()))

        inputs = dict(journal_archive=sha256(compact.ARCHIVE), wheel=sha256(work / 'wheel.bin'),
                      cofactor_source=sha256(work / 'compact-cofactors.cpp'),
                      cell_replay=sha256(PROJECT / 'check_d9_compact_cell.py'),
                      summaries={str(path): sha256(path) for path in input_paths})

    return dict(master=compact.MASTER, cutoff=cutoff, top=compact.TOP, width_cap=width_cap,
                inputs=inputs, word_encoding='unsigned 64-bit little-endian',
                shared=[dict(anchor=anchor, width=width, words=len(words),
                             sha256=hashlib.sha256(word_bytes(words)).hexdigest())
                        for anchor, (width, words) in zip(latest, shared)],
                equal_words=sum(row['words'] for row in matches), matches=matches)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bands', nargs='+', type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.bands), indent=2))
