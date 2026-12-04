#!/usr/bin/env python3
"""Choose marked Rosser levels by directed harmonic and sharp spatial prices."""

import argparse
import gzip
from functools import cache
import json
import math
from pathlib import Path
from struct import iter_unpack, pack, unpack_from

from check_d9_weighted_opening import Q, ceil, fraction, product, rectangle, sharp_lags, weighted
from gen_terminal_1837_spatial import exponents


@cache
def lag_roots(mode, shift):
    alpha, beta = sharp_lags(mode, shift)
    return math.sqrt(alpha), math.sqrt(beta)


@cache
def candidate_routes(a, i, r):
    choices = [(0, 0), (1, 0), (2, 0)]
    for mode, p, t in [(3, r, i), (4, i, r)]:
        def approximate(j):
            u, v, w = exponents(a, p, t, j)
            alpha, beta = lag_roots(mode, j)
            geom = math.hypot(2.55*2**(u/8), 9.72*alpha*2**(v/32), 26.20*beta*2**(w/32))
            return geom*math.sqrt(1+2**(j-p))

        lo, hi = (0 if mode == 3 else 1), p
        while hi-lo > 7:
            step = (hi-lo)//3
            m, n = lo+step, hi-step
            if approximate(m) < approximate(n):
                hi = n
            else:
                lo = m
        choices.extend((mode,j) for j in sorted(range(lo, hi+1), key=approximate)[:3])
    return choices


def select_levels(source, dest, score, trim, profiles, a8_path, profile_prefix, addon, radius, step, weight,
                  cutoff, height_anchor, separate_norms=False):
    dest.mkdir(parents=True, exist_ok=True)
    init = json.loads((source/"opening.json").read_text())
    z = init["Z"] if cutoff is None else cutoff
    height = init["height"] if height_anchor is None else height_anchor
    table = {c+2: [int(word)+addon for word in
                   (profiles/f"{profile_prefix}{z}Channel{c}.txt").read_text().splitlines()]
             for c in range(1, 14)}
    a8 = unpack_from("<28252Q", a8_path.read_bytes(), 28252*8)
    levels = [j for (j,) in iter_unpack("<H",(source/"levels.bin").read_bytes())]
    old = {}
    with gzip.open(source/"methods.tsv.gz", "rt") as stream:
        for line in stream:
            i, j, r, mode, shift, *_ = map(int, line.split())
            old[i,r] = (mode,shift)
    source_first = init["Z"]//4
    if not levels or source_first+len(levels) != ceil(init["Y"],4)-21:
        raise ValueError("the source must have one level for every marked bit")
    first, stop = z//4, ceil(trim,4)-21
    if not first < stop or not 4*height <= score:
        raise ValueError("the selected cutoff, trim, and score are incompatible")
    width = len(table[3])

    def initial_level(i):
        index = i-source_first
        if index < 0:
            return min(width-1, levels[0]-4*index)
        if index >= len(levels):
            return max(9, levels[-1]-4*(index-len(levels)+1))
        return levels[index]
    norm = fraction(248*z,400)
    sector = LevelPricing(score, height, trim, z, norm, table, a8, old, weight, separate_norms)
    output = []
    bits_changed = 0
    old_cost = new_cost = 0
    with gzip.open(dest/"methods.tsv.gz","wt") as stream:
        for i in range(first,stop):
            seed = initial_level(i)
            standard = sector.best(i,seed)
            options = [(standard[0],seed,standard[1])]
            for levy in range(-radius, radius+1, step):
                level = seed+levy
                if levy and 9 <= level < width:
                    cost, shape = sector.best(i,level)
                    options.append((cost,level,shape))
            cost, level, shape = min(options,key=lambda item:item[0])
            output.append(level)
            bits_changed += level!=seed
            old_cost += standard[0]
            new_cost += cost
            for r,(mode,shift) in enumerate(shape):
                stream.write(f"{i}\t{level}\t{r}\t{mode}\t{shift}\n")
    (dest/"levels.bin").write_bytes(pack("<"+"H"*len(output),*output))
    (dest/"opening.json").write_text(json.dumps(init|{"Z":z,"Y":trim,"score":score,"height":height})+"\n")
    print(f"Score {score}, trim {trim}, changed levels {bits_changed}, weighted saving {(old_cost-new_cost)//1000}")


class LevelPricing:
    def __init__(self,score,height,trim,cut,norm,table,a8,old,weight,separate_norms=False):
        self.score, self.height, self.trim, self.cut = score,height,trim,cut
        self.norm,self.table,self.a8,self.old = norm,table,a8,old
        self.weight = weight
        self.separate_norms = separate_norms

    @cache
    def best_word(self,i,r,density):
        options = candidate_routes(self.score,i,r)+[self.old.get((i,r),(0,0))]
        return min((rectangle(mode,shift,i,r,self.score,density,"both",self.separate_norms),mode,shift)
                   for mode,shift in options)

    def best(self,i,level):
        q=(level+3)//4
        skip=min(q-2, max(0,(self.height-45)//2+1-i))
        word = skip
        shapes=[(0,0) for _ in range(skip)]
        for r in range(skip,q-2):
            density=fraction(623,1000) if r>=15 else Q
            if q-r<=15:
                density=min(density,self.table[q-r][level])
            price,mode,shift=self.best_word(i,r,density)
            word+=price
            shapes.append((mode,shift))
        lo,hi=max(self.cut,4*i),min(self.trim,4*(i+1))
        harmonic=product(weighted(4*lo,4*hi,self.trim),Q+ceil(self.a8[level],32))
        spatial=product(fraction(self.trim-lo,self.trim),product(self.norm,word))
        return 1000*harmonic+self.weight*spatial,shapes

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("score", type=int)
    parser.add_argument("trim", type=int)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--a8", type=Path, required=True)
    parser.add_argument("--profile-prefix", default="Width1932Cutoff")
    parser.add_argument("--profile-addon", type=int, default=0)
    parser.add_argument("--level-radius", type=int, default=24)
    parser.add_argument("--level-step", type=int, default=4)
    parser.add_argument("--spatial-weight-milli", type=int, default=1000)
    parser.add_argument("--cutoff", type=int)
    parser.add_argument("--height-anchor", type=int)
    parser.add_argument("--separate-norms", action="store_true")
    args = parser.parse_args()
    if args.level_radius < 0 or args.level_step <= 0 or args.profile_addon < 0 or args.spatial_weight_milli < 0:
        parser.error("the level radius and profile addon must be nonnegative and the step positive")
    if args.level_radius % args.level_step != 0:
        parser.error("the level radius must be a multiple of the step")
    select_levels(args.source, args.destination, args.score, args.trim, args.profiles, args.a8,
                  args.profile_prefix, args.profile_addon, args.level_radius, args.level_step,
                  args.spatial_weight_milli, args.cutoff, args.height_anchor, args.separate_norms)


if __name__ == "__main__":
    main()
