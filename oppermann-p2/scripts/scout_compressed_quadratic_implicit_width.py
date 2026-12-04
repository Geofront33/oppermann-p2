#!/usr/bin/env python3
"""Compare address-level replay work under two implicit group widths."""

from collections import Counter


TOP = 34047


def counts(lo, hi, width):
    labels = [b+(b+11999)//12000 for b in range(lo+width,hi+1,width)]
    hard_degree = Counter(TOP//score for score in labels)
    coefficient_rows = sum((TOP//score+1) for score in labels)
    hard_reads = sum(2*sum(TOP+1-j*score for j in range(1,TOP//score+1)) for score in labels)
    marked_slots = sum(2*sum(max(0,TOP+1-(m+1)*score) for m in range(4)) for score in labels)
    marked_layers = sum(2*sum(max(0,TOP+1-(m+1+j)*score) for m in range(4) for j in range(1,6))
                        for score in labels)
    return len(labels),coefficient_rows,hard_reads,marked_slots,marked_layers,dict(sorted(hard_degree.items()))


def main():
    print("nominal band,width,stages,coefficient rows,hard term reads,marked slots,marked layer reads,hard degree histogram")
    for lo,hi in ((3200,6400),(6400,8192),(3200,8192)):
        for width in (2,4):
            cols = ",".join(map(str,counts(lo,hi,width)))
            print(f"[{lo} {hi}),{width},{cols}")


if __name__=="__main__":
    main()
