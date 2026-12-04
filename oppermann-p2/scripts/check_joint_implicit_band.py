#!/usr/bin/env python3
"""Check rough-15 rows using a checked master trace."""

import argparse
import csv
from itertools import islice
import os
from pathlib import Path

from check_joint_refined_family import BUILD, ROOT, SOURCE, audited, compile_module, put


def rounded_up(n, d):
    return (n + d - 1) // d


def row_data(archive, start, cap, cost=None):
    with (archive / "rows.csv").open(newline="") as row_index:
        row = next((tuple(map(int, line)) for line in csv.reader(row_index) if int(line[0]) == start), None)
    if row is None:
        raise ValueError(f"missing proposed row at {start}")
    lo, hi, rough, expected, max_stage = row
    height = hi - 376
    if lo % 4 or hi % 4 or not lo < hi <= lo + 64 or max_stage > cap:
        raise ValueError(f"row lies outside the checked stage-{cap} family")
    with (archive / f"{lo}.csv").open(newline="") as witness:
        rows = [tuple(map(int, line)) for line in csv.reader(witness)]
    if len(rows) != height - 1920:
        raise ValueError("unexpected quote count")
    stages, prices = [], []
    for k, (score, stage, extra, address, raw, price) in enumerate(rows, 1920):
        if (k != score or not 0 <= stage <= cap or extra != 0 or address != (30128-lo)+4*((k+4)//4)
                or not 0 <= price < 2**40 or raw > height * price):
            raise ValueError(f"inconsistent proposal at score {k}")
        if k % 4 == 0:
            block_stage, block_price = stage, price
        elif (stage, price) != (block_stage, block_price):
            raise ValueError(f"proposal changes within its four-score group at {k}")
        if not stages or stage != stages[-1][1]:
            stages.append((k, stage))
        prices.append(price)
    small,top,tail,mark,margin = (cost or ledger)(archive,lo,hi,rough,prices)
    if margin != expected or expected <= 0:
        raise ValueError("proposed row margin disagrees with the integer words")
    return lo,hi,rough,small,top,tail,mark,expected,stages,prices


def ledger(archive, lo, hi, rough, prices):
    height = hi-376
    small = 0
    with (archive / "refined-low-bank.txt").open() as bank:
        for line in bank:
            score, count, hi_word, lo_word = map(int, line.split())
            mass = (hi_word << 64) + lo_word
            small += count + (prices[score-1920] * mass >> 70)
    top, tail = 0, 0
    for score in range(height-1,2815,-1):
        top = max(top, prices[score-1920])
        tail += rounded_up(top, score)
    mark = small + tail + rounded_up(400000 * top, 1518**3)
    q = 1 << 43
    exponent = min(50, max(0, (lo-1)//128 - (2*hi+383)//384))
    squares = rounded_up(2*q*(1920-752+256),5*(1<<15)*height) + rounded_up(4*q,1<<exponent)
    gross = rough * (3*height-2*hi) // height
    return small,top,tail,mark,gross-mark-squares


def representative_quotes(archive, lo):
    with (archive / f"{lo}.csv").open(newline="") as witness:
        for line in islice(csv.reader(witness),0,None,4):
            score, stage, _, address, raw, _ = map(int,line)
            yield score, (stage,address,raw)


def reuse_previous_quotes(archive, data, previous):
    lo,hi,rough,*_,stages,prices = data
    old_scores = dict(representative_quotes(archive,previous))
    prior = (ROOT / "data" / f"joint-implicit15-{previous}-fees.bin").read_bytes()
    old_height = len(prior)//5+1920
    height = hi-376
    shift = lo-previous
    proposed = prices.copy()
    inherited = 0
    for score, (stage,address,raw) in representative_quotes(archive,lo):
        prior_score = score-shift
        candidate = old_scores.get(prior_score)
        if candidate is None or candidate[:2] != (stage,address):
            continue
        offset = 5*(prior_score-1920)
        old_price = int.from_bytes(prior[offset:offset+5],"little")
        minimum = rounded_up(old_height*old_price+raw-candidate[2],height)
        if minimum > proposed[score-1920]:
            for k in range(score,min(score+4,height)):
                proposed[k-1920] = minimum
        inherited += 1
    small,top,tail,mark,margin = ledger(archive,lo,hi,rough,proposed)
    if margin <= 0 or any(price >= 2**40 for price in proposed):
        return data,0
    return (lo,hi,rough,small,top,tail,mark,margin,stages,proposed),inherited


def source_of(lo,hi,rough,small,top,tail,mark,margin,stage_file,fee_file,cap,previous=None,mass_bound=False):
    height = hi-376
    count = height-1920
    ns = f"OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row{lo}"
    trace = f"Prefix{cap}.traceThrough{cap}"
    source = f'''import OppermannP2.HalfJointImplicitBandPrices
import OppermannP2.HalfJointImplicitReplayThrough{cap}

namespace {ns}

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨{lo},by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨{hi},by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "{stage_file}"
def words : Words := refinedFeeQuotes% "{fee_file}", {count}
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 {height-2816} (0,0) ({top},{tail}) :=
  implicitFeeScan% suffix, "{fee_file}", {count}, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)={small} := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price={mark} :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset={rough} := by decide +kernel

theorem margin : grossWord {rough} {hi} {height} - ({mark}+squareWords {lo} {hi} 15 {height} Grid.Q)={margin} ∧
    {mark}+squareWords {lo} {hi} 15 {height} Grid.Q<grossWord {rough} {hi} {height} := by decide +kernel

private theorem checked : Band.check physical {trace}.state {cap} picked price
    480 {(height+3)//4-480}=true :=
  implicitBandQuotes% geometry, physical, {trace}.state, {cap}, picked, price, 480, {(height+3)//4-480}

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {{n : ℕ}} (row : InFiniteScore {lo} {hi} n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:={trace}.state)
    (picked:=picked) (price:=price)
    row Prefix{cap}.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using {trace}.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end {ns}
'''
    if mass_bound:
        source = source.replace("open JointDusart (TailTheta)",'''open JointDusart (TailTheta)
open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)''',1)
        source = source.replace("#print axioms certified",f'''theorem certified_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {{n : ℕ}} (row : InFiniteScore {lo} {hi} n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass physical massBound prefixError (states:={trace}.state)
    (picked:=picked) (price:=price)
    row Prefix{cap}.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using {trace}.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified
#print axioms certified_of_mass''',1)
    if previous is None:
        return source
    former = f"OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row{previous}"
    source = source.replace("import OppermannP2.HalfJointImplicitBandPrices",f'''import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow{previous}''',1)
    source = source.replace("open JointDusart (TailTheta)",f'''open JointDusart (TailTheta)
open private {former}.checked from OppermannP2.HalfJointImplicitBandRow{previous}''',1)
    count = (height+3)//4-480
    shift = (lo-previous)//4
    return source.replace(f"  implicitBandQuotes% geometry, physical, {trace}.state, {cap}, picked, price, 480, {count}",f'''  Band.Translate.check_of_translate (old:={former}.physical) (lanes:={shift})
    ⟨by decide,by decide⟩ {former}.checked
    (implicitTranslatedBandQuotes% {former}.geometry, geometry, {former}.physical, physical,
      {trace}.state, {cap}, {shift}, {former}.picked, {former}.price, picked, price, 480, {count})''',1)


def prefix_names(first, implicit):
    if implicit:
        return f"HalfJointImplicitBandThrough{first}", f"implicit_through_{first} theta root tail"
    return f"HalfJointRefinedThrough{first}", f"refined_through_{first} theta root"


def join_source(first, rows, implicit_prefix, mass_bound=False):
    end = rows[-1][1]
    base_module, base_call = prefix_names(first, implicit_prefix)
    lines = [f"import OppermannP2.{base_module}"]
    lines += [f"import OppermannP2.HalfJointImplicitBandRow{lo}" for lo,_ in rows]
    lines += ["", "namespace OppermannP2.HalfJoint", "",
              "open LegendreP2.DyadicPrimeMass (Theta4)", "open ExplicitPrimeEstimates (ThetaRoot)",
              "open JointDusart (TailTheta)", "", "set_option Elab.async false",
              "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", "",
              f"theorem implicit_through_{end} (theta : Theta4) (root : ThetaRoot) (tail : TailTheta) {{n : ℕ}}",
              f"    (row : InFiniteScore 13000 {end} n) : HoldsAt n := by",
              f"  by_cases earlier : (n+1)^128 ≤ 2^{first}",
              f"  · exact {base_call} ⟨row.1,earlier⟩"]
    previous = "earlier"
    for lo,hi in rows[:-1]:
        condition = f"before{hi}"
        lines += [f"  by_cases {condition} : (n+1)^128 ≤ 2^{hi}",
                  f"  · exact ImplicitJoint.CheckedBand.Row{lo}.certified theta root tail ⟨(lt_of_not_ge {previous}).le,{condition}⟩"]
        previous = condition
    lines += [f"  exact ImplicitJoint.CheckedBand.Row{rows[-1][0]}.certified theta root tail ⟨(lt_of_not_ge {previous}).le,row.2⟩",
              "", f"#print axioms implicit_through_{end}", ""]
    if mass_bound:
        name = f"implicit_band_{first}_{end}_of_mass"
        lines += ["open ImplicitGroups (MassEdgeBound)", "open HalfGreaves (MarkPrefixBound)", "",
                  f"theorem {name} (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {{n : ℕ}}",
                  f"    (row : InFiniteScore {first} {end} n) : HoldsAt n := by"]
        lower = "row.1"
        for lo,hi in rows[:-1]:
            condition = f"before{hi}"
            lines += [f"  by_cases {condition} : (n+1)^128 ≤ 2^{hi}",
                      f"  · exact ImplicitJoint.CheckedBand.Row{lo}.certified_of_mass massBound prefixError ⟨{lower},{condition}⟩"]
            lower = f"(lt_of_not_ge {condition}).le"
        lines += [f"  exact ImplicitJoint.CheckedBand.Row{rows[-1][0]}.certified_of_mass massBound prefixError ⟨{lower},row.2⟩",
                  "", f"#print axioms {name}", ""]
    lines += ["end OppermannP2.HalfJoint", ""]
    return "\n".join(lines)


def certify(data, scratch, env, cap, previous=None, mass_bound=False):
    *stats,stages,prices = data
    lo=stats[0]
    fee_file=f"joint-implicit15-{lo}-fees.bin"
    stage_file=f"joint-implicit15-{lo}-stages.bin"
    put(ROOT / "data" / fee_file, b"".join(price.to_bytes(5,"little") for price in prices))
    put(ROOT / "data" / stage_file, b"".join(word.to_bytes(2,"little") for run in stages for word in run))
    name=f"HalfJointImplicitBandRow{lo}"
    put(SOURCE / f"{name}.lean",source_of(*stats,stage_file,fee_file,cap,previous,mass_bound).encode())
    log=scratch / f"{name}.log"
    compile_module(name,log,env)
    audited(log,1+mass_bound)
    print(f"checked rough-15 row [{lo},{stats[1]}] with margin {stats[-1]}",flush=True)
    return lo,stats[1]


def publish(first, rows, implicit_prefix, scratch, env, mass_bound=False):
    end = rows[-1][1]
    name = f"HalfJointImplicitBandThrough{end}"
    put(SOURCE / f"{name}.lean",join_source(first,rows,implicit_prefix,mass_bound).encode())
    log = scratch / f"{name}.log"
    compile_module(name,log,env)
    audited(log,1+mass_bound)
    print(f"joined scores 13000 through {end}",flush=True)
    return end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--low", type=int, required=True)
    parser.add_argument("--through", type=int)
    parser.add_argument("--join", action="store_true", help="join to an already checked prefix ending at --low")
    parser.add_argument("--join-every", type=int, help="publish a checked contiguous prefix after this many rows")
    parser.add_argument("--implicit-prefix", action="store_true", help="join to a rough-15 prefix instead of a refined prefix")
    parser.add_argument("--stage-cap", type=int, default=672, help="endpoint of an already checked rough-15 trace")
    parser.add_argument("--reuse-quotes", action="store_true", help="reuse already checked quotes at matching stage and absolute lane")
    parser.add_argument("--stop-file", type=Path, help="finish and join the current prefix when this file appears")
    parser.add_argument("--mass-bound", action="store_true", help="also prove each row from an anchored mass bound and a marked prefix")
    args = parser.parse_args()
    if args.join_every is not None and (not args.join or args.join_every <= 0):
        parser.error("--join-every needs --join and a positive row count")
    base_module, _ = prefix_names(args.low, args.implicit_prefix)
    if args.join and not (BUILD / f"{base_module}.olean").exists():
        parser.error("the requested score prefix has yet to be checked")
    if args.stage_cap < 672 or not (BUILD / f"HalfJointImplicitReplayThrough{args.stage_cap}.olean").exists():
        parser.error("the requested stage prefix has yet to be checked")
    candidates = [row_data(args.archive,args.low,args.stage_cap)]
    if args.through is not None:
        while candidates[-1][1] < args.through:
            candidates.append(row_data(args.archive,candidates[-1][1],args.stage_cap))
        if candidates[-1][1] != args.through:
            parser.error("no proposed row ends at the requested upper score")
    args.scratch.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy()
    sibling=ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"]=os.pathsep.join([str(sibling),env.get("LEAN_PATH","")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"]="1"
    modules = ["HalfJointImplicitBand", "HalfJointImplicitBandPrices"]
    if args.reuse_quotes:
        modules.append("HalfJointImplicitBandTranslate")
    for name in modules:
        src=SOURCE / f"{name}.lean"
        obj=BUILD / f"{name}.olean"
        if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            compile_module(name,args.scratch / f"{name}.log",env)
    accepted = []
    first = args.low
    implicit_prefix = args.implicit_prefix
    failure = None
    with (args.archive / "rows.csv").open(newline="") as row_index:
        predecessors = {int(hi):int(lo) for lo,hi,*_ in csv.reader(row_index)}
    for data in candidates:
        if args.stop_file is not None and args.stop_file.exists():
            break
        original = data
        previous = None
        candidate = predecessors.get(data[0])
        if args.reuse_quotes and candidate is not None and (BUILD / f"HalfJointImplicitBandRow{candidate}.olean").exists():
            data, count = reuse_previous_quotes(args.archive,data,candidate)
            if count > 0:
                previous = candidate
                print(f"proposed {count} inherited quotations at score {data[0]}",flush=True)
        try:
            try:
                accepted.append(certify(data,args.scratch,env,args.stage_cap,previous,args.mass_bound))
            except RuntimeError:
                if previous is None:
                    raise
                name = f"HalfJointImplicitBandRow{data[0]}"
                (args.scratch / f"{name}.log").replace(args.scratch / f"{name}-translated.log")
                print(f"retrying score {data[0]} with direct quotations",flush=True)
                accepted.append(certify(original,args.scratch,env,args.stage_cap,mass_bound=args.mass_bound))
        except RuntimeError as rejected:
            failure = rejected
            break
        if args.join_every == len(accepted):
            first = publish(first,accepted,implicit_prefix,args.scratch,env,args.mass_bound)
            implicit_prefix = True
            accepted = []
    if args.join and accepted:
        publish(first,accepted,implicit_prefix,args.scratch,env,args.mass_bound)
    if failure is not None:
        raise failure


if __name__ == "__main__":
    main()
