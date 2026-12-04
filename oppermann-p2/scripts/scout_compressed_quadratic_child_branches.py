#!/usr/bin/env python3
"""Replay the simplified two-channel bridge with individual child branches removed."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from time import monotonic

from check_compressed_quadratic_choices import substitute


SCALING = """        if (a > 0)
          bound = std::min<i128>(bound, ceildiv(i128(target) * positive.back()[s], a));
"""
INTERPOLATION = """        if (a < target && target < previousWeight)
          bound = std::min<i128>(bound, ceildiv(i128(previousWeight - target) * positive.back()[s]
                                                + (target - a) * full, previousWeight - a));
"""


def variant(source, headers, hard, output, mode):
    text = source.read_text()
    if text.count("constexpr int channels = 2;")!=1:
        raise ValueError("expected the exact two-channel source")
    if mode in ("no-scale","compact"):
        text = substitute(text,SCALING,"")
    if mode in ("no-interpolation","compact"):
        text = substitute(text,INTERPOLATION,"")
    directory = output / mode
    directory.mkdir(parents=True,exist_ok=True)
    linked = directory/"lean-hard.bin"
    if not linked.exists():
        linked.symlink_to(hard.resolve())
    current = directory/"terminal.cpp"
    current.write_text(text)
    exe = directory/"terminal"
    run(["c++","-O3","-std=c++20","-fsanitize=signed-integer-overflow",
         "-fno-sanitize-recover=signed-integer-overflow","-I",headers,current,"-o",exe],check=True)
    begin = monotonic()
    with (directory/"intervals.tsv").open("w") as out, (directory/"budgets.log").open("w") as log:
        result = run([exe],cwd=directory,stdout=out,stderr=log)
    rows = [tuple(map(int,line.split())) for line in (directory/"intervals.tsv").read_text().splitlines()]
    if len(rows)!=416 or result.returncode!=int(min(value for _,_,value in rows)<=0):
        raise ValueError(f"unexpected native exit for {mode}: {result.returncode}, {len(rows)} rows")
    minimum = min(rows,key=lambda row:row[2])
    print(f"{mode}: min {minimum}, last {rows[-1]}, {monotonic()-begin:.2f}s",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("headers",type=Path)
    parser.add_argument("hard",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--jobs",type=int,default=1)
    args = parser.parse_args()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda mode: variant(args.source,args.headers,args.hard,args.output,mode),
                      ("no-scale","no-interpolation","compact")))


if __name__=="__main__":
    main()
