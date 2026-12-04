"""Replay D9 with score-deficit support bounds on both sieve signs."""

import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_fine import ARCHIVE, replay


START, END = 1956, 1972
EXPECTED_MINIMUM = 4076507639, 1956
CHOICES = Path(__file__).resolve().parent / 'data' / 'dyadic-deficit-levels.txt'


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-deficit-') as work:
        replay(Path(work), archive, CHOICES, START, END, EXPECTED_MINIMUM,
               locate_primes=True, weighted_support=True)
