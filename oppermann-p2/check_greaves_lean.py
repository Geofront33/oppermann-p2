"""Replay the first seven checked Greaves rows with one Lean process at a time.

Run with `lake env python3 check_greaves_lean.py` after building the local
project and the optional Greaves modules in ../legendre-p2/lean. Use
--through-row to select a later joined endpoint, --first-only for only the
first row, --family-pilot for the shared column across 17 rows,
--family-9216 for rows 18–20, --cached-through-row for rows 21–36,
--subpacket-row37 for the width-8 fee replay of row 37, --mixed-row38
for the mixed groups in row 38, --mixed-family for a shared score span,
or --initial-bridge for the rows connecting the initial range to Greaves.
"""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


COMMON = (
    "HalfGreaves", "HalfGreavesSquare", "HalfGreavesDensity",
    "HalfGreavesMarks", "HalfGreavesGroups", "HalfGreavesRecurrence",
    "HalfGreavesSeed", "HalfGreavesHard", "HalfGreavesRow",
    "HalfGreavesArchive", "HalfGreavesPacketReplay", "HalfGreavesPilot",
    "HalfGreavesPilotWords",
)

EXTENSIONS = (
    (8, ("Eighth",), "Eight"),
    (10, ("Ninth", "Tenth"), "Ten"),
    (14, ("Eleventh", "Twelfth", "Thirteenth", "Fourteenth"), "Fourteen"),
    (17, ("Fifteenth", "Sixteenth", "Seventeenth"), "Seventeen"),
)

WIDTH32 = ("HalfGreavesMaster", "HalfGreavesFullExact", "HalfGreavesFullExactWords",
           "HalfGreavesFamilyReplay")


def family_9216_modules():
    yield from ("HalfGreavesFamilyBound", "HalfGreavesFamilyBoundMargin", "HalfGreavesFamily9216Data")
    for limit in range(4, 257, 4):
        yield f"HalfGreavesFamily9216Column{limit}"
        if limit == 248:
            yield from ("HalfGreavesFamily9216Margin18", "HalfGreavesFamily9216Transfer",
                        "HalfGreavesFamily9216First")
    yield from ("HalfGreavesFamily9216Margin19", "HalfGreavesFamily9216Margin20", "HalfGreavesFamily9216Final")


def family_9600_modules(last):
    yield from ("HalfGreavesFamilyBound", "HalfGreavesFamilyBoundMargin", "HalfGreavesDescriptorCache",
                "HalfGreavesDescriptor4096", "HalfGreavesCachedProfile", "HalfGreavesFamily9600Data",
                "HalfGreavesFamily9600Transfer", "HalfGreavesFamily9600Margin21")
    for limit in range(4, 253+4*(last-21), 4):
        yield f"HalfGreavesFamily9600Column{limit}"
        if limit >= 252:
            row = 21+(limit-252)//4
            if row != 21:
                yield f"HalfGreavesFamily9600Margin{row}"
            yield f"HalfGreavesFamily9600Row{row}"


def numbered_modules(project, heading):
    sources = (project / "OppermannP2").glob(f"{heading}*.lean")
    return sorted((source.stem for source in sources),
                  key=lambda module: int(module.removeprefix(heading)))


def subpacket_modules():
    yield from ("HalfGreavesFamilyBound", "HalfGreavesFamilyBoundMargin", "HalfGreavesDescriptorCache",
                "HalfGreavesDescriptor4096", "HalfGreavesCachedProfile", "HalfGreavesSubpacketBound",
                "HalfGreavesSubpacketPilot")


def row37_modules(project):
    yield from subpacket_modules()
    yield "HalfGreavesRow37Data"
    yield from packet_margin_modules(project, "HalfGreavesRow37")
    yield from numbered_modules(project, "HalfGreavesRow37Column")
    yield "HalfGreavesRow37"


def mixed_modules():
    yield from subpacket_modules()
    yield from ("HalfGreavesGroupRestrict", "HalfGreavesMixedGroups", "HalfGreavesMixedPhysical",
                "HalfGreavesMixedWords")


def packet_margin_modules(project, prefix):
    yield f"{prefix}Arithmetic"
    yield from numbered_modules(project, f"{prefix}Low")
    yield from numbered_modules(project, f"{prefix}High")
    yield f"{prefix}Totals"


def row38_modules(project):
    yield from mixed_modules()
    yield "HalfGreavesRow38Data"
    yield from packet_margin_modules(project, "HalfGreavesRow38")
    yield from numbered_modules(project, "HalfGreavesRow38Column")
    yield "HalfGreavesRow38"


def mixed_family_modules(project, span, until=None):
    from generate_greaves_mixed_family import FAMILIES

    rows = FAMILIES[span]
    prefix = f"HalfGreavesMixed{span}"
    yield from mixed_modules()
    yield "HalfGreavesMixedFamily"
    yield "HalfGreavesMixedMargin"
    for row in rows:
        data_prefix = "HalfGreavesRow38" if row.name == "MixedRow38" else row.module
        yield f"{data_prefix}Data"
    yield f"{prefix}Data"
    by_count = {row.packets: row for row in rows}
    heading = f"{prefix}Column"
    for module in numbered_modules(project, heading):
        yield module
        row = by_count.get(int(module.removeprefix(heading)))
        if row:
            data_prefix = "HalfGreavesRow38" if row.name == "MixedRow38" else row.module
            yield from packet_margin_modules(project, data_prefix)
            yield row.module
            if row.name == f"MixedRow{until}":
                return
    yield prefix


def chunks(prefix):
    yield from (f"{prefix}Low{i}" for i in range(7))
    yield from (f"{prefix}High{i}" for i in range(9))
    yield f"{prefix}Totals"


def generated_row(project, name):
    prefix = f"HalfGreaves{name}"
    yield f"{prefix}Params"
    yield from numbered_modules(project, f"{prefix}Packets")
    yield f"{prefix}Data"
    yield from numbered_modules(project, f"{prefix}Low")
    yield from numbered_modules(project, f"{prefix}High")
    yield f"{prefix}Totals"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--first-only", action="store_true")
    scope.add_argument("--family-pilot", action="store_true")
    scope.add_argument("--family-9216", action="store_true")
    scope.add_argument("--cached-through-row", type=int, choices=range(21, 37))
    scope.add_argument("--subpacket-row37", action="store_true")
    scope.add_argument("--mixed-row38", action="store_true")
    scope.add_argument("--mixed-family", type=int, choices=(64, 128))
    parser.add_argument("--mixed-until-row", type=int,
                        help="stop a --mixed-family replay at the selected row")
    scope.add_argument("--initial-bridge", action="store_true")
    scope.add_argument("--through-row", type=int, default=7,
                       choices=(7, *(end for end, _, _ in EXTENSIONS), 20, 36, 37, 38, 40, 43, 51))
    parser.add_argument("--with-initial-bridge", action="store_true",
                        help="include the initial bridge in the same replay as --through-row 37 or later")
    parser.add_argument("--memory", type=int, help="Lean memory cap in MiB (7168 for rows 37–51)")
    args = parser.parse_args()
    if args.mixed_until_row is not None:
        from generate_greaves_mixed_family import FAMILIES

        applicable = FAMILIES.get(args.mixed_family, ())
        if all(row.name != f"MixedRow{args.mixed_until_row}" for row in applicable):
            parser.error("--mixed-until-row requires a row in the selected --mixed-family")
    if args.with_initial_bridge and args.through_row < 37:
        parser.error("--with-initial-bridge requires --through-row 37 or later")
    large = args.family_9216 or args.cached_through_row or args.through_row >= 20
    default_memory = 8192 if large else 6144
    if args.subpacket_row37 or args.mixed_row38 or args.mixed_family:
        default_memory = 7168
    memory = args.memory if args.memory is not None else default_memory
    if memory < 1:
        parser.error("memory must be positive")

    project = Path(__file__).resolve().parent
    if args.mixed_family:
        source = project / "OppermannP2" / f"HalfGreavesMixed{args.mixed_family}.lean"
        if not source.is_file():
            parser.error(f"run python3 generate_greaves_mixed_family.py {args.mixed_family} first")
    local = project / ".lake/build/lib/lean"
    sibling = project.parent / "legendre-p2/lean/.lake/build/lib/lean"
    prerequisites = (
        local / "OppermannP2/SieveMass.olean",
        local / "OppermannP2/HalfWheel.olean",
        local / "OppermannP2/Analytic/ExplicitPrimeEstimates.olean",
        sibling / "LegendreP2/GreavesFirstHard4.olean",
        sibling / "LegendreP2/PrimeSquareDensity/Loss.olean",
        sibling / "LegendreP2/TwoCutNumeric.olean",
    )
    for path in prerequisites:
        if not path.is_file():
            parser.error(f"build the prerequisite {path}")

    scratch = Path(tempfile.mkdtemp(prefix="oppermann-greaves-lean-"))
    output = scratch / "oleans"
    library = output / "OppermannP2"
    library.mkdir(parents=True)
    print(f"Greaves build and audit output: {scratch}", flush=True)

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    paths = [str(output), str(sibling), str(local)]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    lean = ["lean", "-j1", f"-M{memory}"]

    if args.initial_bridge:
        modules = [*COMMON, "HalfGreavesPilotData", "HalfGreavesPilotArithmetic",
                   "HalfGreavesReduced", "HalfGreavesReducedWords", "HalfGreavesReducedArithmetic"]
        for power in range(39, 55):
            modules.extend(generated_row(project, f"Initial{power}"))
        modules.append("HalfGreavesInitialBridge")
        theorem = "initial_bridge"
    elif (args.family_pilot or args.family_9216 or args.cached_through_row or
          args.subpacket_row37 or args.mixed_row38 or args.mixed_family):
        modules = [*COMMON, "HalfGreavesReduced", "HalfGreavesReducedWords", *WIDTH32]
        if args.family_pilot:
            modules.append("HalfGreavesFamilyPilot")
            theorem = "FullExact.column_32_readouts"
        else:
            modules.extend(("HalfGreavesPilotData", "HalfGreavesPilotArithmetic",
                            "HalfGreavesReducedArithmetic"))
            if args.family_9216:
                modules.extend(family_9216_modules())
                theorem = "FullExact.Family9216.row20"
            elif args.subpacket_row37:
                modules.extend(row37_modules(project))
                theorem = "SubpacketBound.ExactRow37.row37"
            elif args.mixed_row38:
                modules.extend(row38_modules(project))
                theorem = "MixedPhysical.Row38.row38"
            elif args.mixed_family:
                modules.extend(mixed_family_modules(project, args.mixed_family, args.mixed_until_row))
                if args.mixed_until_row:
                    result = "holds_between_powers" if args.mixed_family == 128 else "holds"
                    theorem = f"MixedFamily.MixedRow{args.mixed_until_row}.{result}"
                else:
                    theorem = f"MixedFamily.Family{args.mixed_family}.holds"
            else:
                modules.extend(family_9600_modules(args.cached_through_row))
                theorem = f"CachedProfile.Family9600.row{args.cached_through_row}"
    else:
        modules = [*COMMON, "HalfGreavesPilotData", "HalfGreavesPilotArithmetic", *chunks("HalfGreavesPilot")]
        theorem = "Pilot.first_explicit"
    if not (args.first_only or args.initial_bridge or args.family_pilot or args.family_9216 or
            args.cached_through_row or args.subpacket_row37 or args.mixed_row38 or args.mixed_family):
        modules.extend(("HalfGreavesReduced", "HalfGreavesReducedWords",
                        "HalfGreavesReducedArithmetic", "HalfGreavesSecondData"))
        modules.extend(chunks("HalfGreavesSecond"))
        modules.append("HalfGreavesTwoRows")
        modules.extend(generated_row(project, "Third"))
        modules.append("HalfGreavesThreeRows")
        for row in ("Fourth", "Fifth"):
            modules.extend(generated_row(project, row))
        modules.append("HalfGreavesFiveRows")
        modules.extend(generated_row(project, "Sixth"))
        modules.append("HalfGreavesSixRows")
        modules.extend(generated_row(project, "Seventh"))
        modules.append("HalfGreavesSevenRows")
        theorem = "seven_rows"
        for end, rows, name in EXTENSIONS:
            if args.through_row < end:
                break
            for row in rows:
                modules.extend(generated_row(project, row))
            modules.append(f"HalfGreaves{name}Rows")
            theorem = f"{name.lower()}_rows"
        if args.through_row >= 20:
            modules.extend(WIDTH32)
            modules.extend(family_9216_modules())
            modules.extend(("HalfGreavesEighteenRows", "HalfGreavesTwentyRows"))
            theorem = "twenty_rows"
        if args.through_row >= 36:
            modules.extend(module for module in family_9600_modules(36) if module not in modules)
            modules.append("HalfGreavesThirtySixRows")
            theorem = "thirty_six_rows"
        if args.through_row >= 37:
            modules.extend(module for module in row37_modules(project) if module not in modules)
            modules.append("HalfGreavesThirtySevenRows")
            theorem = "thirty_seven_rows"
        if args.through_row >= 38:
            modules.extend(module for module in row38_modules(project) if module not in modules)
            modules.append("HalfGreavesThirtyEightRows")
            theorem = "thirty_eight_rows"
        if args.through_row >= 40:
            cutoff = 40 if args.through_row == 40 else None
            modules.extend(module for module in mixed_family_modules(project, 128, cutoff)
                           if module not in modules)
            modules.append("HalfGreavesFortyRows")
            theorem = "forty_rows"
        if args.through_row >= 43:
            modules.append("HalfGreavesFortyThreeRows")
            theorem = "forty_three_rows"
        if args.through_row >= 51:
            modules.extend(module for module in mixed_family_modules(project, 64)
                           if module not in modules)
            modules.append("HalfGreavesFiftyOneRows")
            theorem = "fifty_one_rows"
        if args.with_initial_bridge:
            for power in range(39, 55):
                modules.extend(generated_row(project, f"Initial{power}"))
            modules.append("HalfGreavesInitialBridge")
            theorem = "initial_bridge"

    # Lean selects a search root for the OppermannP2 namespace. Seed that
    # root with compiled prerequisites and keep replayed outputs separate.
    for entry in (local / "OppermannP2").iterdir():
        if entry.name.split(".", 1)[0] not in modules:
            (library / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())

    for module in modules:
        source = project / "OppermannP2" / f"{module}.lean"
        log = scratch / f"{module}.log"
        print(f"Checking {module}", flush=True)
        with log.open("w") as stream:
            result = subprocess.run(
                [*lean, "-o", str(library / f"{module}.olean"), str(source.relative_to(project))],
                cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise SystemExit(f"Lean failed for {module}. See {log}.")

    module = modules[-1]
    audit = scratch / "Audit.lean"
    audit.write_text(
        f"import OppermannP2.{module}\n"
        f"#print axioms OppermannP2.HalfGreaves.{theorem}\n"
        f"#check @OppermannP2.HalfGreaves.{theorem}\n"
    )
    subprocess.run([*lean, str(audit)], cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()
