#!/usr/bin/env python3
"""Replay and join D=-672 refined rows. Invoke via `lake env python3`."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time

from generate_joint_refined_family import certification, pack_witnesses


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "OppermannP2"
BUILD = ROOT / ".lake" / "build" / "lib" / "lean" / "OppermannP2"
FIRST_SCORE = 13640
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def put(path, data):
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_module(name, log, env):
    obj = BUILD / f"{name}.olean"
    src = SOURCE / f"{name}.lean"
    start = time.monotonic()
    with log.open("w") as out:
        status = subprocess.run(["lean","-j1","-M7168","-o",str(obj),str(src)],
                                cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,env=env)
        print(f"elapsed {time.monotonic()-start:.2f}s",file=out)
    if status.returncode != 0:
        raise RuntimeError(f"Lean rejected {name}. See {log}")
    return obj


def certificates(archive, first, wanted):
    expected = first
    with (archive / "rows.csv").open(newline="") as csv_file:
        for lo,hi,base,margin,stage in (tuple(map(int,r)) for r in csv.reader(csv_file)):
            if hi <= expected:
                continue
            if lo != expected or hi-lo > 128 or margin <= 0 or stage > 372:
                raise ValueError(f"invalid row after score {expected}")
            yield lo,hi,base,margin
            expected = hi
            if hi == wanted:
                return
            if hi > wanted:
                break
    raise ValueError(f"the archive has no contiguous endpoint at {wanted}")


def propose(archive, lo, hi, base, quartets):
    name = f"HalfJointRefinedRow{lo}"
    namespace = f"OppermannP2.HalfJoint.RefinedRows.Row{lo}"
    file = f"joint-refined-{lo}-fees.bin"
    stages = f"joint-refined-{lo}-stages.bin"
    with (archive / f"{lo}.csv").open(newline="") as csv_file:
        rows = [tuple(map(int,r)) for r in csv.reader(csv_file)]
    runs, packed = pack_witnesses(rows,lo,hi,quartets)
    run_bytes = b"".join(v.to_bytes(2,"little") for r in runs for v in r)
    fee_path = ROOT / "data" / file
    stage_path = ROOT / "data" / stages
    put(fee_path,packed)
    put(stage_path,run_bytes)
    source = certification(namespace,name,file,lo,hi,base,[r[-1] for r in rows])
    replay = "HalfJointRefinedQuartets" if quartets else "HalfJointRefinedFamilyReplay"
    source = source.replace(f"import OppermannP2.{name}",f"import OppermannP2.{replay}",1)
    row = f"""def geometry : Geometry := ⟨{(25728-lo)//4},by decide⟩

def picked : ℕ → ℕ := refinedPicks% "{stages}"

def quotes : Words := refinedFeeQuotes% "{file}",{len(rows)}

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry {hi} picked price 2048 {len(rows)} = true :=
  refinedCheck% geometry,{hi},picked,price,2048,{len(rows)}

"""
    if quartets:
        row = f"""def geometry : Geometry := ⟨{(25728-lo)//4},by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "{stages}"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "{file}",{len(rows)}

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry {hi} pickedAtScore priceAtScore 512 {len(rows)//4} = true :=
  refinedCheckFour% geometry,{hi},pickedAtScore,priceAtScore,512,{len(rows)//4}

theorem checked : check geometry {hi} picked price 2048 {len(rows)} = true :=
  full_of_four geometry (hi:={hi}) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

"""
    source = source.replace("private def suffixInput",row+"private def suffixInput",1)
    return name,source,fee_path,stage_path


def audited(log, count=1):
    reported = log.read_text()
    lists = re.findall(r"depends on axioms:\s*\[([^]]*)\]",reported)
    absent = reported.count("does not depend on any axioms")
    if (len(lists)+absent != count or
            any(not {name.strip() for name in line.split(",")}.issubset(AXIOMS) for line in lists)):
        raise RuntimeError(f"the expected Lean axiom audit is missing. See {log}")


def base_module(first):
    if first == FIRST_SCORE:
        return "HalfJointFiveRefinedRows", "five_refined_rows"
    return f"HalfJointRefinedThrough{first}", f"refined_through_{first}"


def join_body(rows, first):
    end = rows[-1][1]
    _, theorem = base_module(first)
    lines = ["", "namespace OppermannP2.HalfJoint", "",
             "open LegendreP2.DyadicPrimeMass (Theta4)",
             "open ExplicitPrimeEstimates (ThetaRoot)", "",
             "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", "",
             f"theorem refined_through_{end} (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}",
             f"    (row : InFiniteScore 13000 {end} n) : HoldsAt n := by",
             f"  by_cases earlier : (n+1)^128 ≤ 2^{first}",
             f"  · exact {theorem} theta root ⟨row.1,earlier⟩"]
    previous = "earlier"
    for lo,hi in rows[:-1]:
        condition = f"before{hi}"
        lines += [f"  by_cases {condition} : (n+1)^128 ≤ 2^{hi}",
                  f"  · exact RefinedRows.Row{lo}.certified theta root ⟨(lt_of_not_ge {previous}).le,{condition}⟩"]
        previous = condition
    lines += [f"  exact RefinedRows.Row{rows[-1][0]}.certified theta root ⟨(lt_of_not_ge {previous}).le,row.2⟩",
              "",f"#print axioms refined_through_{end}","","end OppermannP2.HalfJoint",""]
    return "\n".join(lines)


def join(rows, first, modules, state, env):
    end = rows[-1][1]
    name = f"HalfJointRefinedThrough{end}"
    base, _ = base_module(first)
    imports = "\n".join(f"import OppermannP2.{target}" for target in [base,*modules])
    source = imports+"\n"+join_body(rows,first)
    put(SOURCE / f"{name}.lean",source.encode())
    log = state / f"{name}.log"
    compile_module(name,log,env)
    audited(log)
    print(f"joined [13000,{end}] with standard axioms",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("state",type=Path)
    parser.add_argument("--from-score",type=int,default=FIRST_SCORE)
    parser.add_argument("--through",type=int,required=True)
    parser.add_argument("--join-every",type=int,default=8)
    parser.add_argument("--batch-size",type=int,default=1)
    parser.add_argument("--seconds",type=int,help="stop at a checked batch boundary after this duration")
    parser.add_argument("--quartets",action="store_true",help="check the first score of each four-score group")
    args = parser.parse_args()
    if args.join_every <= 0 or args.batch_size <= 0:
        parser.error("the join and batch sizes must be positive")
    if args.seconds is not None and args.seconds <= 0:
        parser.error("the duration must be positive")
    deadline = time.monotonic()+args.seconds if args.seconds is not None else None
    rows = list(certificates(args.archive,args.from_score,args.through))
    args.state.mkdir(parents=True,exist_ok=True)
    env = os.environ.copy()
    sibling = ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(sibling),env.get("LEAN_PATH","")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"] = "1"
    common = ["HalfJointRefinedFamilyRow","HalfJointRefinedFamilyReplay",base_module(args.from_score)[0]]
    if args.quartets:
        common.append("HalfJointRefinedQuartets")
    proof_sources = [SOURCE / f"{name}.lean" for name in common]
    proof_objects = [BUILD / f"{name}.olean" for name in common]
    for name,src,obj in zip(common,proof_sources,proof_objects):
        if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            compile_module(name,args.state / f"{name}.log",env)
    proof_input = [hash_file(p) for p in proof_objects]
    accepted = []
    modules = []
    previous_join = 0
    for pos in range(0,len(rows),args.batch_size):
        if accepted and deadline is not None and time.monotonic() >= deadline:
            print(f"time limit reached at checked score {accepted[-1][1]}",flush=True)
            break
        batch = rows[pos:pos+args.batch_size]
        drawn = [propose(args.archive,lo,hi,base,args.quartets) for lo,hi,base,_ in batch]
        if len(batch) == 1:
            name,source,*_ = drawn[0]
        else:
            name = f"HalfJointRefinedRows{batch[0][0]}To{batch[-1][1]}"
            imports = "\n".join(drawn[0][1].splitlines()[:2])
            source = imports+"\n\n"+"\n".join("\n".join(x[1].splitlines()[3:]) for x in drawn)+"\n"
        path = SOURCE / f"{name}.lean"
        put(path,source.encode())
        files = [path]+[p for card in drawn for p in card[2:]]
        log = args.state / f"{name}.log"
        marker = args.state / f"{name}.sha256"
        obj = BUILD / f"{name}.olean"
        hashes = "\n".join(proof_input+[hash_file(p) for p in files])
        if (not marker.exists() or not obj.exists() or not log.exists() or
                marker.read_text() != hashes+"\n"+hash_file(obj)):
            compile_module(name,log,env)
            audited(log,len(batch))
            put(marker,(hashes+"\n"+hash_file(obj)).encode())
        modules.append(name)
        for lo,hi,_,margin in batch:
            accepted.append((lo,hi))
            print(f"checked [{lo},{hi}] margin {margin}",flush=True)
        if len(accepted)-previous_join >= args.join_every:
            join(accepted,args.from_score,modules,args.state,env)
            previous_join = len(accepted)
    if len(accepted)>previous_join:
        join(accepted,args.from_score,modules,args.state,env)


if __name__ == "__main__":
    main()
