#!/usr/bin/env python3
"""Generate a tiled Lean packet with one native endpoint and no internal state files."""

import argparse

from gen_compressed_quadratic_unit_batch import load, program
from gen_compressed_quadratic_unit_stage import MODULE, ROOT, WIDTH


def stage_plan(tile, offset, scores):
    if not 0 < tile <= 34176 or not 0 <= offset < 34048:
        raise ValueError("invalid tile size or physical cutoff")
    plans = [load(score) for score in scores]
    for (_, earlier, _), (_, later, _) in zip(plans, plans[1:]):
        if earlier["score"] != later["previous_level"] or earlier["nominal"] + 1 != later["previous_index"]:
            raise ValueError("the recorded stages do not form a consecutive packet")
    return plans


def checkpoint_columns(path, score, offset):
    if (ROOT / path).stat().st_size != 80 * WIDTH:
        raise ValueError("expected ten dense native checkpoint columns")
    lines = []
    names = [f"hardP{score}", f"hardN{score}"] + [f"mark{score}_{m}{sign}" for m in range(4) for sign in ("U", "L")]
    for column, name in enumerate(names):
        sign = "true" if column >= 2 else "false"
        lines.append(f'private def {name} := PackedUnitSpread.expand {sign} {WIDTH-offset}')
        lines.append(f'  (unitCompactSuffixColumn% "{path}" {offset} {column})')
    joins = ",".join(f"⟨mark{score}_{m}U,mark{score}_{m}L⟩" for m in range(4))
    lines.append(f"private def snapshot{score} : PackedStage := ⟨⟨hardP{score},hardN{score}⟩,{joins}⟩")
    return lines


def generate(tile, offset, scores, physical=False, anchor_from=None, cache_corrections=False):
    plans = stage_plan(tile, offset, scores)
    first = plans[0][1]["previous_level"]
    kind = "CachedTilePacket" if cache_corrections else "TilePacket"
    stem = f"{kind}{first}To{scores[-1]}From{offset}By{tile}"
    runner = "runCached" if cache_corrections else "run"
    endpoint = plans[-1][0] / "columns.bin"
    if anchor_from is None:
        anchor = None
        anchor_module = f"{MODULE}Thin{first}"
        seed = f"(StageThin{first}.output.suffix {offset})"
    else:
        if anchor_from >= first:
            raise ValueError("the preceding packet must start below the current seed score")
        anchor = f"{kind}{anchor_from}To{first}From{offset}By{tile}"
        anchor_module = f"HalfTerminalQuadraticPackedUnit{anchor}"
        seed = f"{anchor}.output"

    lines = [
        f"import OppermannP2.{anchor_module}",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitTileConstruct",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitSpread",
        "",
        f"namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}",
        "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitBatch PackedUnitCompactWords",
        "open PackedUnitSuffixSound (programFrom)",
        "",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 55000",
        "set_option exponentiation.threshold 30000000",
        "noncomputable section",
        "",
    ]
    for _, meta, routes in plans:
        lines.extend(line.replace(" : Program :=", " : PackedUnitBatch.Program :=")
                     for line in program(meta, routes, canonical=True))

    lines.extend(checkpoint_columns(endpoint, scores[-1], offset))
    stages = ",".join(f"program{score}" for score in scores)
    lines.extend([
        "",
        f"abbrev output : PackedStage := snapshot{scores[-1]}",
        f"def stages : List Program := [{stages}]",
        "",
        f"theorem checked : PackedUnitTileConstruct.{runner} {tile} {offset}",
        f"    {seed} stages=some output :=",
        f'  checkPackedUnit% "{stem}" (some output)',
        "",
        "#print axioms checked",
        "",
        "end",
        f"end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}",
        "",
    ])
    source = ROOT / "OppermannP2" / f"HalfTerminalQuadraticPackedUnit{stem}.lean"
    source.write_text("\n".join(lines))
    print(source.relative_to(ROOT))
    if physical:
        generate_physics(tile, offset, first, stem, plans, anchor, cache_corrections, seed)


def generate_physics(tile, offset, first, packet, plans, anchor, cache_corrections, seed):
    stem = f"Physical{packet}"
    lines = [
        "import OppermannP2.HalfTerminalQuadraticPackedUnitTileConstructSound",
        f"import OppermannP2.HalfTerminalQuadraticPackedUnit{packet}",
    ]
    if anchor is not None:
        lines.append(f"import OppermannP2.HalfTerminalQuadraticPackedUnitPhysical{anchor}")
    lines.extend([
        "",
        f"namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}",
        "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitTileConstruct PackedUnitSuffixSound",
        "open CompressedSchedule (level priorAt markedAt weight recordedStage recordedStage_marked)",
        "",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 55000",
        "noncomputable section",
        "",
    ])
    declarations, proof = [], []
    for index, (_, meta, _) in enumerate(plans):
        j = meta["nominal"]
        previous = meta["previous_index"]
        declarations.append(f"⟨{j},({packet}.stages[{index}]).routes⟩")
        align = "rfl"
        if previous != j:
            align = f"align{meta['score']}"
            lines.extend([
                f"private theorem {align} : markedAt {previous}=markedAt {j} := by",
                f"  have recorded : recordedStage {j}={previous} := by decide +kernel",
                "  rw [←recorded,recordedStage_marked]",
            ])
        proof.extend(["by decide", "by decide", "by decide +kernel", "by decide", align])
    initial = plans[0][1]["previous_index"]
    final = plans[-1][1]["nominal"] + 1
    receipt = f"{packet}.checked"
    if cache_corrections:
        receipt = "computed"
        lines.extend([
            f"private theorem computed : run {tile} {offset} {seed} {packet}.stages=some {packet}.output := by",
            "  rw [←runCached_eq]",
            f"  exact {packet}.checked",
        ])
    lines.extend([
        f"private def plan : List PlannedStage := [{','.join(declarations)}]",
        f"private theorem valid : planned {initial} plan := ⟨{','.join(proof)},trivial⟩",
        f"abbrev output : PackedStage := {packet}.output",
        "",
        "theorem verified {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)",
        "    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :",
        f"    ∃ state : TerminalWords, state.Sound Grid.Q n A lo (level {final}) false",
        f"      (priorAt 0) (markedAt {final}) weight ∧ state.SameSuffix (readSuffix {offset} output) {offset} := by",
    ])
    run = f"run_sound (tile:={tile}) (offset:={offset}) (plan:=plan) (by decide) valid {receipt}"
    if anchor is None:
        lines.extend([
            f"  exact {run}",
            f"    (StageThin{first}.sound large fits band scope side)",
            f"    (readSuffix_agrees {offset} StageThin{first}.output) large fits band scope side",
        ])
    else:
        lines.extend([
            f"  obtain ⟨_,prior,agrees⟩ := Physical{anchor}.verified large fits band scope side",
            f"  exact {run} prior agrees large fits band scope side",
        ])
    lines.extend(["", "#print axioms verified", "", "end", "end " +
                  f"OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}", ""])
    source = ROOT / "OppermannP2" / f"HalfTerminalQuadraticPackedUnit{stem}.lean"
    source.write_text("\n".join(lines))
    print(source.relative_to(ROOT))


def generate_staged(tile, offset, scores, anchor_from=None):
    plans = stage_plan(tile, offset, scores)
    first = plans[0][1]["previous_level"]
    initial_index = plans[0][1]["previous_index"]
    page_count = (34048-offset+tile-1)//tile
    stem = f"TileReplay{first}To{scores[-1]}From{offset}By{tile}"
    if anchor_from is None:
        anchor_module = f"{MODULE}Thin{first}"
        seed = f"StageThin{first}.output.suffix offset"
    else:
        if anchor_from >= first:
            raise ValueError("the preceding packet must start below the current seed score")
        anchor = f"TileReplay{anchor_from}To{first}From{offset}By{tile}"
        anchor_module = f"HalfTerminalQuadraticPackedUnit{anchor}"
        seed = f"{anchor}.output"
    lines = [
        f"import OppermannP2.{anchor_module}",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitTileChain",
        "import OppermannP2.HalfTerminalQuadraticPackedUnitSpread",
        "",
        f"namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}",
        "",
        "open LegendreP2 LegendreP2.FiniteSieve PackedUnitCompactWords PackedUnitTileChain PackedUnitSuffixSound",
        "open CompressedSchedule (group level priorAt markedAt weight recordedStage recordedStage_marked)",
        "",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 55000",
        "set_option exponentiation.threshold 30000000",
        "noncomputable section",
        "",
        f"private abbrev offset : ℕ := {offset}",
        f"private abbrev tileSize : ℕ := {tile}",
        f"private abbrev seed : PackedStage := {seed}",
        "",
    ]
    before = "seed"
    for path, meta, routes in plans:
        score = meta["score"]
        j = meta["nominal"]
        previous = meta["previous_index"]
        saved = f"snapshot{score}"
        p = f"program{score}"
        lines.extend(line.replace(" : Program :=", " : PackedUnitBatch.Program :=")
                     for line in program(meta, routes, canonical=True))
        lines.extend(checkpoint_columns(path / "columns.bin", score, offset))
        lines.extend([
            f"private def entry{score} : Stage := ⟨{j},{saved},routes{score}⟩",
            f"private def page{score} (i : ℕ) : Bool := PackedUnitSuffixSound.checkWindow {p} offset {before} {saved}",
            "  (first offset tileSize i) (length offset tileSize i)",
            f"private theorem legal{score} : checkRoutes offset {before} {p}=true :=",
            f'  checkPackedUnit% "staged {score} routes" true',
        ])
        for page in range(page_count):
            lines.extend([
                f"private theorem page{score}_{page} : page{score} {page}=true :=",
                f'  checkPackedUnit% "staged {score} tile {page}" true',
            ])
        align = "rfl"
        if j != previous:
            align = f"align{score}"
            lines.extend([
                f"private theorem {align} : markedAt {previous}=markedAt {j} := by",
                f"  have h : recordedStage {j}={previous} := by decide +kernel",
                "  rw [←h,recordedStage_marked]",
            ])
        lines.extend([
            f"private theorem stage{score} : Stage.Checked offset tileSize {previous} {before} entry{score} := by",
            f"  refine ⟨by decide,by decide,by decide +kernel,by decide,{align},legal{score},?_⟩",
            "  intro i inside",
            f"  change i<{page_count} at inside",
            "  apply window_of_check",
            f"  show page{score} i=true",
            "  interval_cases i",
        ])
        lines.extend(f"  · exact page{score}_{page}" for page in range(page_count))
        lines.append("")
        before = saved
    entries = ",".join(f"entry{score}" for score in scores)
    proofs = ",".join(f"stage{score}" for score in scores)
    final = plans[-1][1]["nominal"] + 1
    lines.extend([
        f"private def stages : List Stage := [{entries}]",
        f"private theorem checked : Checked offset tileSize {initial_index} seed stages := ⟨{proofs},trivial⟩",
        f"abbrev output : PackedStage := snapshot{scores[-1]}",
        "theorem verified {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)",
        "    (band : InFiniteScore lo hi n) (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :",
        f"    ∃ actual : TerminalWords, actual.Sound Grid.Q n A lo (level {final}) false (priorAt 0) (markedAt {final}) weight ∧",
        "      actual.SameSuffix (readSuffix offset output) offset :=",
    ])
    if anchor_from is None:
        lines.extend([
            f"  checked_sound (by decide : 0<tileSize) checked (StageThin{first}.sound large fits band scope side)",
            f"    (readSuffix_agrees offset StageThin{first}.output) large fits band scope side",
        ])
    else:
        lines[-1] += " by"
        lines.extend([
            f"  obtain ⟨_,prior,agrees⟩ := {anchor}.verified large fits band scope side",
            "  exact checked_sound (by decide : 0<tileSize) checked prior agrees large fits band scope side",
        ])
    lines.extend([
        "",
        "#print axioms verified",
        "",
        "end",
        f"end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay.{stem}",
        "",
    ])
    source = ROOT / "OppermannP2" / f"HalfTerminalQuadraticPackedUnit{stem}.lean"
    source.write_text("\n".join(lines))
    print(source.relative_to(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="verify each window against recorded checkpoints")
    parser.add_argument("--physical", action="store_true", help="also prove the physical conclusion of an endpoint packet")
    parser.add_argument("--cache-corrections", action="store_true", help="compute the six correction words once per stage")
    parser.add_argument("--anchor-from", type=int, help="use a preceding packet with the same cutoff and tile size")
    parser.add_argument("--tile", type=int, default=2048)
    parser.add_argument("offset", type=int)
    parser.add_argument("scores", type=int, nargs="+")
    args = parser.parse_args()
    if args.staged:
        if args.physical or args.cache_corrections:
            parser.error("--physical and --cache-corrections apply to endpoint packets")
        generate_staged(args.tile, args.offset, args.scores, args.anchor_from)
    else:
        generate(args.tile, args.offset, args.scores, args.physical, args.anchor_from, args.cache_corrections)


if __name__ == "__main__":
    main()
