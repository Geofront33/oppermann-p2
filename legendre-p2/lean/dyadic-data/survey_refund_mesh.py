"""Find a sufficient ordered rectangle mesh for each fixed high anchor.

Run with the full upper/lower lane dump and a table of h, target, z, Y, M, E.
All costs, lower bounds and fades are integer computations. With --all the
output includes every mesh, including ones with a negative margin.
"""
import argparse
import mmap
from functools import cache
from math import isqrt
import sys
from pathlib import Path

Q = 2**43
NORMAL = 36**4
GRIDS = [(64, 256), (32, 128), (16, 64), (8, 32), (4, 16),
         (2, 8), (2, 4), (1, 4), (1, 2), (1, 1)]


def up(n, d):
    return (n + d - 1) // d


def lower(v):
    if v < 213:
        return 0
    a = v - 1
    return max(0, Q//a - up(Q, 2*a*a) - up(650*Q, (69*a//400)**5))


def weighted(v, y):
    a = v - 1
    mass = up(Q, a) - Q//(2*a*a) + up(Q, 3*a**3) + up(650*Q, (69*a//400)**5)
    return min(up(up(Q*(y-a), y)*mass, Q), max(0, mass-Q//y))


@cache
def decay(j):
    # Reproduce Grid.upper(-48*j) including its intermediate upper roundings.
    root = 2*Q
    for _ in range(7):
        radicand = root*Q
        root = isqrt(radicand)
        root += root*root < radicand
    whole, fraction = divmod(-48*j, 128)
    high = Q
    for _ in range(fraction):
        high = up(high*root, Q)
    return high << whole if whole >= 0 else up(high, 1 << -whole)


def probe(cfg, words, cumulative, anchor, every):
    h, target, z, y, main, error = anchor
    offset = 2*(cfg.master-4*h)
    width = cfg.width
    first = cfg.first
    cap = (width-1-offset)//4
    if not (0 <= offset and 4*y+offset < width and first <= z < cfg.top):
        raise ValueError(f"height {h} does not fit the specified master window")

    def start(v, lower_side):
        return ((v-first)*2+lower_side)*width + offset

    base = Q - words[start(z, 1)]
    tail = sum(up(weighted(v, y)*(Q+words[start(z, 0)+4*v]), Q)
               for v in range(4*((y+3)//4-21)+1, y+1))
    direct = up(6*up(Q*124*z, 400), Q)
    estimates = []
    for j in range(target-h):
        end = 4*(h+j+1)
        if not (2*y <= end < 3*y and end <= z+2*y):
            raise ValueError(f"height {h} has invalid endpoint {end}")
        estimates.append(base*(Q*(3*y-end)//y)//Q-main-up(error*decay(j), Q)-tail-direct)
    for dp, dq in GRIDS:
        fund = gain = count = max_t = 0
        p = z
        while p < cfg.top:
            v = min(cfg.top, p+dp)
            q, t = p, v
            m = cumulative[v]-cumulative[p]
            while t <= cap-v:
                digit = words[start(v, 1)+4*(v+t)]
                if digit < Q and 4*h > y+v+t:
                    diagonal = (q == p)
                    s = max(0, m-1) if diagonal else cumulative[t]-cumulative[q]
                    top = m*s*(Q-digit)*z*NORMAL
                    bottom = Q*Q*v*(NORMAL+65)*y*(2 if diagonal else 1)
                    fee = top*(4*h-y-v-t)//bottom
                    if fee:
                        fund += fee
                        gain += top//bottom
                        count += 1
                        max_t = max(max_t, t)
                if t == cap-v:
                    break
                q, t = t, min(cap-v, t+dq)
            p = v
        margin = min(x+fund+4*(j+1)*gain for j, x in enumerate(estimates))
        if every or margin > 0 or (dp,dq)==GRIDS[-1]:
            print(h, target, z, y, main, error, base, tail, fund, gain, dp, dq,
                  count, max_t, margin, flush=True)
        if margin > 0 and not every:
            break


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("lanes", type=Path)
    cli.add_argument("anchors", type=Path)
    cli.add_argument("--master", type=int, default=7200)
    cli.add_argument("--width", type=int, default=14449)
    cli.add_argument("--first", type=int, default=386)
    cli.add_argument("--top", type=int, default=820)
    cli.add_argument("--all", action="store_true")
    cfg = cli.parse_args()
    if sys.byteorder != "little":
        raise ValueError("the lane file contains little-endian 64-bit digits")
    cumulative = [0]
    for i in range(1, cfg.width//4+1):
        cumulative.append(cumulative[-1]+lower(i))
    with cfg.lanes.open("rb") as infile, mmap.mmap(infile.fileno(),0,access=mmap.ACCESS_READ) as raw:
        words = memoryview(raw).cast("Q")
        if len(words) != 2*cfg.width*(cfg.top-cfg.first+1):
            raise ValueError("incomplete upper/lower lane dump")
        for line in cfg.anchors.read_text().splitlines():
            probe(cfg, words, cumulative, list(map(int, line.split())), cfg.all)
        words.release()


if __name__ == "__main__":
    main()
