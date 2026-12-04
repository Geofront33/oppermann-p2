#!/usr/bin/env python3
"""Extract the address-indexed hard slopes from the existing 128-stage replay."""

import argparse
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_rebate800_wide_rows import (
    ARCHIVE, REUSE_PROFILE, fixed_intervals, rebate800_header, reuse_archived_routes,
    source_for_intervals,
)


def export(output):
    archive = ARCHIVE / 'ordinary-two'
    base = archive / 'native-inputs'
    source = base / 'terminal.cpp'
    code = reuse_archived_routes(source_for_intervals(source, list(fixed_intervals(REUSE_PROFILE))), 128)
    anchor = '  if (stage % 128 == 0) checkpoint = hard;'
    if code.count(anchor) != 1:
        raise ValueError('the checkpoint hook has changed')
    code = code.replace(anchor, anchor + '''
  static Vec slope(22706);
  for (const Route &route : routes.at(stage)) {
    for (int s = route.left; s < route.right && s < 33141; ++s)
      slope.at(s-10435) = checkpoint.at(s+route.offset);
  }
  if (stage == 2336) {
    std::ofstream data("wide-checkpoint-hard.bin", std::ios::binary);
    for (std::uint64_t word : slope)
      for (int offset = 0; offset < 64; offset += 8)
        data.put(char((word >> offset) & 255));
    if (!data) throw std::runtime_error("failed to write the checkpoint tape");
  }''')
    with TemporaryDirectory(prefix='oppermann-wide-hard-export-') as path:
        work = Path(path)
        native = work / 'terminal.cpp'
        native.write_text(code)
        (work / 'terminal_sieve.hpp').write_text(rebate800_header(source, False))
        for name in ('affine-head-bands.bin', 'common-tail-runs.bin'):
            (work / name).symlink_to(archive / name)
        for width in (1, 4):
            (work / f'old-tail-{width}.bin').symlink_to(archive / f'tail-{width}.bin')
        (work / 'lean-hard.bin').symlink_to(base / 'lean-hard.bin')
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-I', str(base),
                        '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                        native, '-o', worker], check=True)
        result = subprocess.run([worker, '1', '7440', '128', '0', '1600', '1', '2816', '4',
                                 '3200', '4', '6400', '8'], cwd=work, capture_output=True, text=True)
        if result.returncode:
            raise ValueError(result.stderr)
        data = (work / 'wide-checkpoint-hard.bin').read_bytes()
        if len(data) != 22706*8 or any(word >= 2**63 for word, in struct.iter_unpack('<Q', data)):
            raise ValueError('invalid checkpoint tape')
        output.write_bytes(data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    export(parser.parse_args().output)
