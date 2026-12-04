#!/usr/bin/env python3
"""Generate packed Lean receipts for adjacent simplified native checkpoints."""

import argparse
import json
from itertools import groupby
from pathlib import Path
from struct import pack

from scout_compressed_quadratic_stage_routes import ceildiv, route_inputs
from scout_compressed_quadratic_unit_candidate import PHYSICAL_COUNT, Q, WIDTH, digest


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = Path("data/handoff-2026-12-03/quadratic/bridge-to-d9/odd-choice-pilot")
MODULE = "HalfTerminalQuadraticPackedUnitReplay"


def suffix(m, upper):
    return f"{m}{'U' if upper else 'L'}"


def source(code, name):
    if code < 2:
        return f".{'fallback' if code else 'neighbor'} {name}"
    return f".truncation {code-2} {name}"


def generate(hard_bank, previous, latest, nominal, previous_index, thin, dense=False, previous_dense=False):
    before, saved, codes, level, score, size, occupancy, coefficients, evaluate = route_inputs(hard_bank,previous,latest)
    if nominal is None:
        if score>2816:
            raise ValueError("pass a nominal index for a later block")
        nominal = score-1601
    if previous_index is None:
        if level<=2816:
            previous_index = level-1600
        else:
            previous_suffix = "-thin-dense" if previous_dense else "-thin" if thin else ""
            previous_archive = ARCHIVE/("unit-stage"+str(level)+previous_suffix)
            previous_index = json.loads((ROOT/previous_archive/"stage.json").read_text())["nominal"]+1
    if not 0<previous_index<=nominal:
        raise ValueError("the predecessor state index must be positive and at most the current nominal index")
    skipped = previous_index!=nominal
    columns = []
    known = []
    routes = {}
    orders = set()

    def add(name, values, signed=False):
        if len(values)!=WIDTH:
            raise ValueError(f"incorrect candidate width for {name}")
        columns.append((name,signed,values))

    add("hardP",[row[0] for row in saved]+[0]*(WIDTH-PHYSICAL_COUNT))
    add("hardN",[-row[1] for row in saved]+[0]*(WIDTH-PHYSICAL_COUNT))
    for m in range(4):
        for up in (True,False):
            index = 2+2*m+(not up)
            lo = (m+1)*score
            group = suffix(m,up)
            add("mark"+group,[0]*lo+[row[index] for row in saved[lo:]]+[0]*(WIDTH-PHYSICAL_COUNT),True)
            selected = []
            for s in range(lo,PHYSICAL_COUNT):
                code = (codes[s]>>(4*(index-2)))%16
                value = saved[s][index]
                if evaluate(s,m,up,code,False)!=value:
                    raise ValueError(f"native offer disagrees at {m}, {up}, {s}")
                corner = code>7 or evaluate(s,m,up,code,True)!=value
                selected.append(("corner",code,value,s) if corner else ("column",code))
            start = lo
            pieces = []
            uses = set()
            for choice, entries in groupby(selected):
                stop = start+sum(1 for _ in entries)
                pieces.append((start,stop,choice))
                start = stop
                if choice[0]=="column":
                    uses.add(choice[1])
            routes[m,up] = pieces
            if thin:
                continue
            for code in sorted(uses):
                name = f"candidate{group}_{code}"
                stop = PHYSICAL_COUNT if code<2 else PHYSICAL_COUNT-(code-2)*score
                add(name,[0]*lo+[evaluate(s,m,up,code,True) for s in range(lo,stop)]+[0]*(WIDTH-stop),True)
                known.append((m,up,code,name))
                if code>=2:
                    orders.add(code-2)
    for j in sorted(orders):
        high = coefficients[j+1][1] if j+1<len(coefficients) else 0
        add(f"corr{j}",[ceildiv(high*row[0],Q) for row in before]+[0]*(WIDTH-PHYSICAL_COUNT))
    mode = "ThinDense" if dense else "Thin" if thin else ""
    previous_mode = "ThinDense" if previous_dense else "Thin" if thin else ""
    archive_suffix = "-thin-dense" if dense else "-thin" if thin else ""
    archive = ARCHIVE/("unit-stage"+str(score)+archive_suffix)
    (ROOT/archive).mkdir(parents=True,exist_ok=True)
    data = archive/"columns.bin"
    (ROOT/data).write_bytes(b"".join(pack(f"<{WIDTH}q",*value) for _,_,value in columns))
    (ROOT/archive/"SHA256SUMS").write_text(digest(ROOT/data))
    (ROOT/archive/"routes.json").write_text(json.dumps(
        [{"channel":m,"upper":up,"pieces":pieces} for (m,up),pieces in routes.items()],indent=2)+"\n")
    (ROOT/archive/"stage.json").write_text(json.dumps(
        {"nominal":nominal,"previous_index":previous_index,"previous_level":level,"score":score,"size":size,
         "occupancy":occupancy,"coefficients":coefficients},indent=2)+"\n")

    previous_out = "PackedUnitTruncation.MarkHigher1601.output" if level==1601 else f"Stage{previous_mode}{level}.output"
    previous_sound = "PackedUnitSchedule.first_state" if level==1601 else f"Stage{previous_mode}{level}.sound"
    imports = f"import OppermannP2.HalfTerminalQuadraticPackedUnit{'Thin' if thin else 'File'}"
    if dense:
        imports += "\nimport OppermannP2.HalfTerminalQuadraticPackedUnitSpread"
    if level!=1601:
        imports += f"\nimport OppermannP2.{MODULE}{previous_mode}{level}"
    low = ",".join(str(lo) for lo,_ in coefficients)
    high = ",".join(str(hi) for _,hi in coefficients)
    marks = ",".join(f"⟨mark{m}U,mark{m}L⟩" for m in range(4))
    lines = [imports,"","/-! Generated from adjacent native unit-spaced stages. -/","",
             "namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay",f"namespace Stage{mode}{score}","",
             "open LegendreP2 LegendreP2.FiniteSieve PackedUnitPrograms PackedUnitStage",
             "open PackedUnitTruncation.MarkHigher1601 (unitRead)",
             "set_option Elab.async false","set_option maxRecDepth 65000","set_option maxHeartbeats 0",
             f"set_option exponentiation.threshold {30000000 if dense else 10000000}","noncomputable section",""]
    if dense:
        lines += ["open PackedUnitCompactWords",""]
    for i,(name,signed,_) in enumerate(columns):
        if dense:
            sign = str(signed).lower()
            lines.append(f'private def {name} : ℕ := PackedUnitSpread.expand {sign} {WIDTH}'
                         f' (unitCompactColumn% "{data}" {i})')
        else:
            lines.append(f'private def {name} : ℕ := unitStageColumn% "{data}" {i} {"signed" if signed else "unsigned"}')
    lines += ["",f"def output : PackedStage := ⟨⟨hardP,hardN⟩,{marks}⟩",
              f"private def frozen : Group := freezeGroup {score} {size} #[{low}] #[{high}]",""]
    if thin:
        lines += [f"private def corrections := PackedUnitThin.defaultCorrections {previous_out} frozen",""]
    else:
        lines += ["private def corrections : ℕ → ℕ"]
        lines += [f"  | {j} => corr{j}" for j in sorted(orders)]
        lines += ["  | _ => 0",""]
    lines += [
              f"def context : Context := ⟨{previous_out},output,frozen,{level},{level-944},{occupancy},corrections⟩",
              "", "theorem hard_checked :",
              "    Simd.stage HardReplay.ops terminalHigh context.group context.old.hard=some context.saved.hard :=",
              '  checkPackedUnit% "hard pair" (some output.hard)',""]
    for j in sorted(orders):
        lines += [f"private theorem correction{j} : CorrectionChecked context {j} :=",
                  f'  checkPackedUnit% "correction {j}" (some corr{j})']
    for m,up,code,name in known:
        sign = str(up).lower()
        lines += [f"private theorem ready_{name} : Evaluated context {m} {sign} ({source(code,name)}) :=",
                  f'  checkPackedUnit% "{name}" (some {name})']
    for (m,up),pieces in routes.items():
        lines += thin_column_lean(m,up,pieces) if thin else column_lean(m,up,pieces,score)
    lines += ["","def columns (m : ℕ) (small : m < 4) (up : Bool) : ColumnChecked context m up := by",
              "  interval_cases m <;> cases up"]
    for m in range(4):
        lines += [f"  · exact column{m}L",f"  · exact column{m}U"]
    needed_scope = "" if level==1601 else " scope side"
    param_type = f"StageParameters context {nominal}" if not skipped else f"StageParametersFrom context {previous_index} {nominal}"
    lines += ["",f"private theorem parameters : PackedUnitSchedule.{param_type} := by",
              "  exact ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩",""]
    if skipped:
        lines += [f"private theorem recorded : CompressedSchedule.recordedStage {nominal}={previous_index} := by decide +kernel",
                  f"private theorem unchanged : CompressedSchedule.markedAt {previous_index}=CompressedSchedule.markedAt {nominal} := by",
                  f"  rw [←recorded,CompressedSchedule.recordedStage_marked]",""]
    apply_sound = ("PackedUnitSchedule.stage_sound_from parameters (by decide) (by decide) "
                   "(by decide) (by decide) unchanged" if skipped else
                   "PackedUnitSchedule.stage_sound parameters (by decide) (by decide) (by decide)")
    lines += [
              "theorem sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)",
              "    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :",
              f"    (unitRead output).Sound Grid.Q n A lo (CompressedSchedule.level {nominal+1}) false",
              f"      (CompressedSchedule.priorAt 0) (CompressedSchedule.markedAt {nominal+1}) CompressedSchedule.weight :=",
              f"  {apply_sound} hard_checked columns",
              f"    ({previous_sound} large fits band{needed_scope}) large fits band scope side",
              "","#print axioms sound","","end",f"end Stage{mode}{score}","end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay",""]
    (ROOT/f"OppermannP2/{MODULE}{mode}{score}.lean").write_text("\n".join(lines))
    intervals = sum(map(len,routes.values()))
    exceptions = sum(choice[0]=="corner" for pieces in routes.values() for _,_,choice in pieces)
    print(f"stage {score}: {len(columns)} packed columns, {intervals} intervals, {exceptions} scalar exceptions")
    print(digest(ROOT/data),end="")


def column_lean(m, up, pieces, score):
    sign = str(up).lower()
    group = suffix(m,up)
    seeds = []
    terms = []
    for start,stop,choice in pieces:
        if choice[0]=="corner":
            _,code,value,_ = choice
            seeds.append(f"⟨{stop},.corner {code} ({value})⟩")
            terms.append(f'(.corner (by decide) (by decide) (by decide) (checkPackedUnit% "corner {group} {start}" true))')
        else:
            _,code = choice
            name = f"candidate{group}_{code}"
            seeds.append(f"⟨{stop},{source(code,name)}⟩")
            if code==0:
                terms.append(f"(.neighbor (by decide) ready_{name})")
            elif code==1:
                terms.append(f"(.fallback ready_{name})")
            else:
                terms.append(f"(.truncation (by unfold Endpoint; decide +kernel) correction{code-2} ready_{name})")
    nested = ".done (by decide)"
    for term in reversed(terms):
        nested = f".next {term} ({nested})"
    return [
        "",f"private def pieces{group} : List Piece := ["+",".join(seeds)+"]",
        f"private theorem runs{group} : RunsChecked context {m} {sign} (({m}+1)*{score}) pieces{group} :=",
        f"  {nested}",f"private theorem assemble{group} : packed context {m} pieces{group}=mark{group} :=",
        f'  checkPackedUnit% "assembled {group}" mark{group}',
        f"private def column{group} : ColumnChecked context {m} {sign} :=",
        f"  ⟨pieces{group},runs{group},assemble{group}⟩",
    ]


def thin_column_lean(m, up, pieces):
    sign = str(up).lower()
    group = suffix(m,up)
    runs = []
    for _,stop,choice in pieces:
        if choice[0]=="corner":
            _,code,value,_ = choice
            kind = f".corner {code} ({value})"
        else:
            _,code = choice
            if code==0:
                kind = ".neighbor"
            elif code==1:
                kind = ".fallback"
            else:
                kind = f".truncation {code-2}"
        runs.append(f"⟨{stop},{kind}⟩")
    return [
        "",f"private def plan{group} : List PackedUnitThin.Run := ["+",".join(runs)+"]",
        f"private theorem checked{group} : PackedUnitThin.check context {m} {sign} plan{group}=true :=",
        f'  checkPackedUnit% "reflected column {group}" true',
        f"private def column{group} : ColumnChecked context {m} {sign} :=",
        f"  PackedUnitThin.checkedColumn checked{group}",
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hard_bank",type=Path)
    parser.add_argument("previous",type=Path)
    parser.add_argument("latest",type=Path)
    parser.add_argument("--nominal-index",type=int)
    parser.add_argument("--previous-state-index",type=int,help="nominal index of the recorded predecessor")
    parser.add_argument("--thin",action="store_true",help="recompute temporary candidates in the kernel")
    parser.add_argument("--dense",action="store_true",help="store 64-bit columns in a separate thin archive")
    parser.add_argument("--previous-dense",action="store_true",help="import the dense version of the predecessor")
    args = parser.parse_args()
    if args.previous_dense and not args.dense:
        parser.error("--previous-dense requires --dense")
    generate(args.hard_bank,args.previous,args.latest,args.nominal_index,args.previous_state_index,
             args.thin or args.dense,args.dense,args.previous_dense)


if __name__=="__main__":
    main()
