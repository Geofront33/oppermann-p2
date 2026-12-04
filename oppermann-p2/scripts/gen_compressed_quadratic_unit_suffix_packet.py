#!/usr/bin/env python3
"""Generate a stage packet using only the checked anchor and the final suffix."""

import argparse
from hashlib import sha256
from pathlib import Path

from gen_compressed_quadratic_unit_batch import load, program
from gen_compressed_quadratic_unit_stage import ARCHIVE, MODULE, ROOT, WIDTH


def generate(offset, scores, physical=False, anchor_from=None, anchor_offset=None, reuse_run=False,
             canonical_anchor=False):
    if not 0 <= offset < 34048:
        raise ValueError("the suffix must have at least one physical address")
    if anchor_offset is not None and (anchor_from is None or not 0 <= anchor_offset <= offset):
        raise ValueError("an earlier suffix cutoff requires a preceding packet and may only increase")
    if canonical_anchor and anchor_from is None:
        raise ValueError("--canonical-anchor requires --anchor-from")
    if anchor_offset is None:
        anchor_offset = offset
    stages = [load(score) for score in scores]
    for (_, earlier, _), (_, later, _) in zip(stages, stages[1:]):
        if (earlier["score"] != later["previous_level"] or
                earlier["nominal"] + 1 != later["previous_index"]):
            raise ValueError("the selected packet plans must be adjacent")
    previous = stages[0][1]["previous_level"]
    final = scores[-1]
    stem = f"{previous}To{final}From{offset}"
    if reuse_run:
        stem = "Canonical" + stem
    if anchor_from is None:
        anchor_module = f"{MODULE}Thin{previous}"
        seed = f"StageThin{previous}.output.suffix {offset}"
        physical_anchor = None
    else:
        if anchor_from >= previous:
            raise ValueError("the preceding suffix packet must start below this packet")
        anchor_stem = f"{anchor_from}To{previous}From{anchor_offset}"
        if canonical_anchor:
            anchor_stem = "Canonical" + anchor_stem
        anchor_module = f"HalfTerminalQuadraticPackedUnitSuffix{anchor_stem}"
        seed = f"Suffix{anchor_stem}.output"
        if anchor_offset < offset:
            seed += f".suffix ({offset}-{anchor_offset})"
        physical_anchor = f"Physical{anchor_stem}"
    lanes = WIDTH-offset
    out = ARCHIVE/f"unit-suffix-{previous}-{final}-from-{offset}"
    raw = (ROOT/stages[-1][0]/"columns.bin").read_bytes()
    if len(raw)!=80*WIDTH:
        raise ValueError("expected ten thin columns")
    (ROOT/out).mkdir(parents=True,exist_ok=True)
    words = b"".join(raw[8*(i*WIDTH+offset):8*((i+1)*WIDTH)] for i in range(10))
    tape = out/"columns.bin"
    if (ROOT/tape).exists():
        if (ROOT/tape).read_bytes() != words:
            raise ValueError(f"the retained checkpoint differs from {tape}")
    else:
        (ROOT/tape).write_bytes(words)
    (ROOT/out/"SHA256SUMS").write_text(f"{sha256(words).hexdigest()}  columns.bin\n")
    lines = [
        "import OppermannP2.HalfTerminalQuadraticPackedUnitConstructSuffix",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitSpread",
        f"import OppermannP2.{anchor_module}", "",
        "/-! Generated unit-spaced suffix packet. -/", "",
        f"namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.Suffix{stem}", "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitBatch PackedUnitCompactWords", "",
        "set_option Elab.async false", "set_option maxHeartbeats 0", "set_option maxRecDepth 25000",
        "set_option exponentiation.threshold 30000000", "noncomputable section", "",
    ]
    if reuse_run:
        lines.insert(0, "import OppermannP2.HalfTerminalQuadraticPackedUnitSuffixPieces")
        lines.append("open PackedUnitSuffixSound (programFrom checkedRun)\n")
    for _, meta, routes in stages:
        lines += program(meta, routes, canonical=reuse_run)
    names = ["hardP","hardN"]+[f"mark{m}{sign}" for m in range(4) for sign in ("U","L")]
    for i, name in enumerate(names):
        sign = "true" if i>=2 else "false"
        lines.append(f'private def {name} : ℕ := PackedUnitSpread.expand {sign} {lanes}'
                     f' (unitCompactWindowColumn% "{tape}" {lanes} {i})')
    join = ",".join(f"⟨mark{m}U,mark{m}L⟩" for m in range(4))
    parts = ",".join(f"program{score}" for score in scores)
    run = "checkedRun" if reuse_run else "runSuffix"
    lines += ["",f"def output : PackedStage := ⟨⟨hardP,hardN⟩,{join}⟩",
              f"def stages : List Program := [{parts}]", "",
              f"theorem checked : {run} {offset} ({seed}) stages=some output :=",
              f'  checkPackedUnit% "suffix packet {stem}" (some output)',
              "", "#print axioms checked", "",
              "end",f"end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.Suffix{stem}",""]
    source = ROOT/f"OppermannP2/HalfTerminalQuadraticPackedUnitSuffix{stem}.lean"
    source.write_text("\n".join(lines))
    print(source.relative_to(ROOT))
    if physical:
        generate_physics(offset, previous, stem, stages, seed, physical_anchor, anchor_offset, reuse_run)


def generate_physics(offset, anchor, stem, stages, seed, physical_anchor, anchor_offset, reuse_run):
    packet = f"Suffix{stem}"
    name = f"Physical{stem}"
    lines = [
        "import OppermannP2.HalfTerminalQuadraticPackedUnitSuffix" + ("Pieces" if reuse_run else "Schedule"),
        f"import OppermannP2.HalfTerminalQuadraticPackedUnit{packet}",
    ]
    if physical_anchor is not None:
        lines.append(f"import OppermannP2.HalfTerminalQuadraticPackedUnitSuffix{physical_anchor}")
    lines += [
        "",
        "/-! Generated physical certificate using only the retained suffix packet. -/", "",
        f"namespace OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound.{name}", "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitReplay PackedUnitBatch CompressedSchedule", "",
        "set_option Elab.async false", "set_option maxHeartbeats 0", "set_option maxRecDepth 25000",
        "set_option exponentiation.threshold 30000000", "noncomputable section", "",
        f"private abbrev offset : ℕ := {offset}",
        f"private abbrev seed : PackedStage := {seed}",
        f"abbrev output : PackedStage := {packet}.output", "",
    ]
    previous = "seed"
    remaining = f"{packet}.checked"
    for index, (_, meta, _) in enumerate(stages):
        score, j, prior = meta["score"],meta["nominal"],meta["previous_index"]
        saved = "output" if index+1==len(stages) else f"state{score}"
        route = f"routes{score}"
        context = f"ctx{score}"
        lines.append(f"private abbrev {route} := ({packet}.stages[{index}]).routes")
        if saved!="output":
            step = "checkedStep" if reuse_run else "stepSuffix"
            lines.append(f"private def {saved} : PackedStage :=")
            lines.append(f"  ({step} offset {previous} (programFrom {prior} {j} {route})).getD {previous}")
        lines.append(f"private def {context} := contextFrom {prior} {j} offset {route} {previous} {saved}")
        if reuse_run:
            stage_program = f"{packet}.stages[{index}]"
            if saved == "output":
                result = f"checked_run_last (p:={stage_program}) (before:={previous}) (output:=output) {remaining}"
            else:
                tail = f"{packet}.stages.drop {index+1}"
                lines += [f"private theorem path{score} :",
                          f"    checkedStep offset {previous} ({stage_program})=some {saved} ∧",
                          f"      checkedRun offset {saved} ({tail})=some output :=",
                          f"  checked_run_step (p:={stage_program}) (ps:={tail}) {remaining}"]
                result = f"path{score}.1"
                remaining = f"path{score}.2"
            lines += [f"private theorem parts{score} : HardChecked offset (group {j}) {previous} {saved} ∧",
                      f"    (∀ m < 4,∀ up, Nonempty (Column {context} offset m up ({saved}.word m up))) :=",
                      f"  checkedStep_parts (p:={stage_program}) (offset:=offset) (before:={previous}) (saved:={saved}) ({result})",
                      f"private theorem hard{score} : HardChecked offset (group {j}) {previous} {saved} := parts{score}.1"]
        else:
            lines += [f"private theorem hard{score} : HardChecked offset (group {j}) {previous} {saved} :=",
                      f'  checkPackedUnit% "physical suffix {score} hard" (some {saved}.hard)']
            for m in range(4):
                for sign, label in (("false","L"),("true","U")):
                    check = f"checkColumn {context} offset {m} {sign} ({route} {m} {sign}) ({saved}.word {m} {sign})"
                    lines += [f"private theorem checked{score}_{m}{label} :", f"    {check}=true :=",
                              f'  checkPackedUnit% "physical suffix {score} column {m}{label}" true']
        lines += ["",f"private def columns{score} (m : ℕ) (small : m < 4) (up : Bool) :",
                  f"    Column {context} offset m up ({saved}.word m up) :="]
        if reuse_run:
            lines.append(f"  Classical.choice (parts{score}.2 m small up)")
        else:
            lines[-1] += " by"
            lines.append("  interval_cases m <;> cases up")
            for m in range(4):
                for label in ("L", "U"):
                    lines.append(f"  · exact column_of_check checked{score}_{m}{label}")
        if prior!=j:
            lines += [
                "", f"private theorem aligned{score} : markedAt {prior}=markedAt {j} := by",
                f"  have recorded : recordedStage {j}={prior} := by decide +kernel",
                "  rw [←recorded,recordedStage_marked]",
            ]
        lines.append("")
        previous = saved
    final = stages[-1][1]["nominal"]+1
    lines += [
        "theorem verified {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)",
        "    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :",
        f"    ∃ completed : TerminalWords, completed.Sound Grid.Q n A lo (level {final}) false",
        f"        (priorAt 0) (markedAt {final}) weight ∧ completed.SameSuffix (readSuffix offset output) offset := by",
    ]
    if physical_anchor is None:
        prior_sound = f"(StageThin{anchor}.sound large fits band scope side)"
        prior_agrees = f"(readSuffix_agrees offset StageThin{anchor}.output)"
    else:
        lines.append(f"  obtain ⟨_,seedSound,seedAgrees⟩ := {physical_anchor}.verified large fits band scope side")
        prior_sound = "seedSound"
        prior_agrees = "seedAgrees"
        if anchor_offset < offset:
            prior_agrees = f"(crop_agreement (show {anchor_offset} ≤ {offset} by decide) seedAgrees)"
    for index, (_, meta, _) in enumerate(stages):
        score, j, prior = meta["score"],meta["nominal"],meta["previous_index"]
        action = "exact" if index+1==len(stages) else f"obtain ⟨_,sound{score},agrees{score}⟩ :="
        alignment = "rfl" if prior==j else f"aligned{score}"
        lines += [
            f"  {action} PackedUnitSuffixSound.sound_from (previous:={prior}) (j:={j})",
            f"    (by decide) (by decide) (by decide +kernel) (by decide) {alignment}",
            f"    {prior_sound} {prior_agrees} hard{score} columns{score} large fits band scope side",
        ]
        prior_sound,prior_agrees=f"sound{score}",f"agrees{score}"
    lines += ["","#print axioms verified","","end",
              f"end OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound.{name}",""]
    source = ROOT/f"OppermannP2/HalfTerminalQuadraticPackedUnitSuffix{name}.lean"
    source.write_text("\n".join(lines))
    print(source.relative_to(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offset",type=int)
    parser.add_argument("scores",type=int,nargs="+")
    parser.add_argument("--physical",action="store_true",help="also verify each transition against the prime schedule")
    parser.add_argument("--anchor-from", type=int,
                        help="start of an existing preceding suffix packet ending at the predecessor score")
    parser.add_argument("--anchor-offset", type=int, help="cutoff of the preceding suffix packet")
    parser.add_argument("--reuse-run", action="store_true", help="derive column values from the checked canonical run")
    parser.add_argument("--canonical-anchor", action="store_true", help="use a preceding packet generated with --reuse-run")
    options = parser.parse_args()
    generate(options.offset, options.scores, options.physical, options.anchor_from, options.anchor_offset,
             options.reuse_run, options.canonical_anchor)


if __name__ == "__main__":
    main()
