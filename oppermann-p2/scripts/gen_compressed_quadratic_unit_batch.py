#!/usr/bin/env python3
"""Generate a compact batch from adjacent reflected stage plans."""

import argparse
import json

from gen_compressed_quadratic_unit_stage import ARCHIVE, ROOT


def load(score):
    path = ARCHIVE / f"unit-stage{score}-thin"
    meta = json.loads((ROOT/path/"stage.json").read_text())
    routes = json.loads((ROOT/path/"routes.json").read_text())
    if meta["score"]!=score:
        raise ValueError(f"requested score {score} differs from the stage file")
    return path,meta,routes


def program(meta, routes, canonical=False):
    score = meta["score"]
    previous = meta["previous_level"]
    low = ",".join(str(lo) for lo,_ in meta["coefficients"])
    high = ",".join(str(hi) for _,hi in meta["coefficients"])
    lines = [f"private def routes{score} : ℕ → Bool → List PackedUnitThin.Run"]
    for route in routes:
        pieces = []
        for _,stop,choice in route["pieces"]:
            if choice[0]=="corner":
                _,code,value,_ = choice
                kind = f".corner {code} ({value})"
            elif choice[1]<2:
                kind = ".fallback" if choice[1] else ".neighbor"
            else:
                kind = f".truncation {choice[1]-2}"
            pieces.append(f"⟨{stop},{kind}⟩")
        sign = str(route["upper"]).lower()
        channel = route["channel"]
        lines.append(f"  | {channel},{sign} => ["+",".join(pieces)+"]")
    lines += ["  | _,_ => []",f"private def program{score} : Program :="]
    if canonical:
        lines += [f"  programFrom {meta['previous_index']} {meta['nominal']} routes{score}", ""]
        return lines
    lines += [
              f"  ⟨freezeGroup {score} {meta['size']} #[{low}] #[{high}],{previous},{previous-944},{meta['occupancy']},routes{score}⟩",
              f"private theorem parameters{score} : Parameters program{score} {meta['nominal']} :=",
              "  ⟨by decide +kernel,rfl,rfl,by decide +kernel,by decide⟩",""]
    return lines


def generate(scores, construct=False, thin_anchor=False):
    stages = [load(score) for score in scores]
    first = stages[0][1]
    last = stages[-1][1]
    for (_,earlier,_),(_,later,_) in zip(stages,stages[1:]):
        if earlier["score"]!=later["previous_level"] or earlier["nominal"]+1!=later["nominal"]:
            raise ValueError("the selected batch plans must be adjacent")
    anchor = first["previous_level"]
    end = last["score"]
    j = first["nominal"]
    after = last["nominal"]+1
    data = stages[-1][0]/"columns.bin"
    variant = "Construct" if construct else "Batch"
    namespace = "ConstructThrough" if construct else "Through"
    imports = [f"import OppermannP2.HalfTerminalQuadraticPackedUnit{variant}"]
    if construct:
        imports.append("import OppermannP2.HalfTerminalQuadraticPackedUnitSpread")
    if anchor==1601:
        before = "PackedUnitTruncation.MarkHigher1601.output"
        prior = "PackedUnitSchedule.first_state large fits band"
    elif thin_anchor:
        imports.append(f"import OppermannP2.HalfTerminalQuadraticPackedUnitReplayThin{anchor}")
        before = f"StageThin{anchor}.output"
        prior = f"StageThin{anchor}.sound large fits band scope side"
    else:
        imports.append(f"import OppermannP2.HalfTerminalQuadraticPackedUnit{variant}Through{anchor}")
        before = f"{namespace}{anchor}.output"
        prior = f"{namespace}{anchor}.sound large fits band scope side"
    lines = imports+["","/-! Generated packed replay batch retaining only its final state. -/","",
                     "namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay",f"namespace {namespace}{end}","",
                     "open LegendreP2 LegendreP2.FiniteSieve PackedUnitBatch",
                     "open PackedUnitTruncation.MarkHigher1601 (unitRead)",
                     "set_option Elab.async false","set_option maxHeartbeats 0","set_option maxRecDepth 65000",
                     f"set_option exponentiation.threshold {30000000 if construct else 10000000}",
                     "noncomputable section",""]
    if construct:
        lines += ["open PackedUnitCompactWords",""]
    for _,meta,routes in stages:
        lines += program(meta,routes)
    parts = ",".join(f"program{score}" for score in scores)
    names = ["hardP","hardN"]+[f"mark{m}{sgn}" for m in range(4) for sgn in ("U","L")]
    for index,name in enumerate(names):
        if construct:
            lines.append(f'private def {name} : ℕ := PackedUnitSpread.expand {str(index>=2).lower()} 34176'
                         f' (unitCompactColumn% "{data}" {index})')
        else:
            lines.append(f'private def {name} : ℕ := unitStageColumn% "{data}" {index} {"unsigned" if index<2 else "signed"}')
    marks = ",".join(f"⟨mark{m}U,mark{m}L⟩" for m in range(4))
    valid = "trivial"
    for score in reversed(scores):
        valid = f"⟨parameters{score},by decide,{valid}⟩"
    run = "runConstruct" if construct else "run"
    run_sound = "runConstruct_sound" if construct else "run_sound"
    lines += ["",f"def output : PackedStage := ⟨⟨hardP,hardN⟩,{marks}⟩",
              f"private def programs : List Program := [{parts}]","",
              f"private theorem checked : {run} {before} programs=some output :=",
              f'  checkPackedUnit% "batch {scores[0]} to {end}" (some output)',"",
              f"private theorem valid : Valid {j} programs := {valid}","",
              "theorem sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)",
              "    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :",
              f"    (unitRead output).Sound Grid.Q n A lo (CompressedSchedule.level {after}) false",
              f"      (CompressedSchedule.priorAt 0) (CompressedSchedule.markedAt {after}) CompressedSchedule.weight :=",
              f"  {run_sound} checked valid (by decide) ({prior}) large fits band scope side",
              "","#print axioms sound","","end",f"end {namespace}{end}","end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay",""]
    path = ROOT/f"OppermannP2/HalfTerminalQuadraticPackedUnit{variant}Through{end}.lean"
    path.write_text("\n".join(lines))
    print(path.relative_to(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scores",type=int,nargs="+")
    parser.add_argument("--construct",action="store_true",help="construct verified columns and save a dense endpoint")
    parser.add_argument("--thin-anchor",action="store_true",help="start at an individually verified thin stage")
    args = parser.parse_args()
    generate(args.scores,args.construct,args.thin_anchor)


if __name__=="__main__":
    main()
