"""Join the separate D9 arithmetic replays and check every active band."""

import csv
import gzip
import json
from collections import defaultdict

import check_d9_height
import check_d9_middle
import check_d9_terminal
import replay_d9_band12
import replay_d9_integer_endpoints
import replay_d9_literal_envelopes
import replay_d9_scaled_endpoints
import replay_d9_shared_chords
from check_d9_terminal import HERE, Q, require


def compressed(name):
    with gzip.open(HERE / name, "rt", encoding="utf-8") as source:
        return json.load(source)


def score_cover(band, cells, cover):
    start, stop = (int(cover[band][key]) for key in ("score_start", "score_stop"))
    frontier = start
    for lower, upper in sorted(cells):
        require(lower < upper, ("empty arithmetic panel", band, lower))
        if lower <= frontier:
            frontier = max(frontier, upper)
    require(frontier >= stop, ("unchecked scores in D9 band", band, frontier, stop))


def verify_literal_envelopes(rows, cover):
    keys = defaultdict(list)
    for row in rows:
        band = int(row["band"])
        key = (band, row["source"], int(row["panel"]))
        keys[key].append(row)
    intervals = defaultdict(list)
    values = defaultdict(list)
    for (band, source, panel), endpoints in keys.items():
        require(len(endpoints) == 2, ("unpaired literal endpoint", band, source, panel))
        left, right = endpoints
        common = set(left) - {"side", "displacement", "floor"}
        require(all(left[key] == right[key] for key in common) and left["side"] == "left" and
                (right["side"] == "right" or left == right),
                ("inconsistent literal panel", band, source, panel))
        formula = left["formula"]
        require(formula in {"quarterEnvelopeMargin", "dualEnvelopeMargin", "envelopeMargin"} and
                0 <= int(left["B"]) <= Q and int(left["Y"]) > 0 and
                min(int(left[k]) for k in ("slow", "fast", "rounding", "square", "refund")) >= 0,
                ("invalid literal envelope", band, panel))
        start, stop = replay_d9_literal_envelopes.score(left), replay_d9_literal_envelopes.score(right)
        stride = 1 if formula == "quarterEnvelopeMargin" else 4
        require(start == stride * panel <= stop and int(left["displacement"]) >= 0 and
                stop + stride <= 3 * int(left["Y"]),
                ("invalid literal endpoint score", band, panel))
        intervals[band].append((start, stop + stride))
        for row in endpoints:
            margin = replay_d9_literal_envelopes.evaluate(row)
            require(margin > int(row["reserve"]) > 0 and margin // 1 == int(row["floor"]),
                    ("invalid literal endpoint margin", band, panel))
            values[band].append(int(row["floor"]))
    for band, cells in intervals.items():
        score_cover(band, cells, cover)
    return values


def verify_integer_endpoints(rows, cover):
    intervals = defaultdict(list)
    values = defaultdict(list)
    for row in rows:
        band, first, past = (int(row[key]) for key in ("band", "first", "past"))
        margin = replay_d9_integer_endpoints.margin(row)
        require(margin == int(row["margin"]) > 0 and
                int(row["square"]) >= check_d9_terminal.dyadic_square(4 * first, int(row["z"])),
                ("invalid integer endpoint comparison", band, first))
        intervals[band].append((4 * first, 4 * past))
        values[band].append(margin)
    for band, cells in intervals.items():
        score_cover(band, cells, cover)
    return values


def verify_all_margins(table, report, samples, compact, isolated, chords, panels):
    cover = {int(row["index"]): row for row in table("d9-bands.tsv")}
    result = {}

    def install(kind, grouped):
        for index, values in grouped.items():
            require(index in cover and index not in result and min(values) > 0,
                    ("invalid or duplicate completed band", index))
            result[index] = (kind, int(min(values)))

    def by_band(rows, value):
        grouped = defaultdict(list)
        for row in rows:
            grouped[int(row["band"])].append(int(row[value]))
        return grouped

    require(samples == {3}, "missing grouped D8 example")
    install("grouped pair refunds", {3: [int(r["margin"]) for r in table("d9-sample-receipts.tsv")
                                         if int(r["a"]) >= 1968]})
    for kind, filename, key, census in (
        ("packed receipts", "d9-compact-margins.tsv", "margin", compact),
        ("isolated direct margins", "d9-isolated-cells.tsv", "margin", isolated),
        ("signed chords", "d9-signed-chords.tsv", "archive_margin", chords),
        ("quarter-score panels", "d9-quarter-panels.tsv", "margin_floor", panels),
    ):
        verified = by_band(table(filename), key)
        require(verified.keys() == census, ("wrong replay census", filename))
        install(kind, verified)

    band12 = replay_d9_band12.replay(table("d9-band12-formulas.tsv"))
    copy = [tuple(int(row[key]) for key in ("score", "margin_floor_before_slack", "margin_floor_after_slack"))
            for row in table("d9-band12-margins.tsv")]
    require(copy == band12, "band 12 archive differs from the active formulas")
    install("signed chord, active band 12", {12: [row[-1] for row in band12]})

    shared = table("d9-active-shared-chords.tsv")
    replay_d9_shared_chords.check(shared)
    install("shared signed chords", by_band(shared, "margin_floor"))

    literal = verify_literal_envelopes(table("d9-active-literal-envelopes.tsv"), cover)
    require(len(literal) == 27, "incorrect literal-envelope band count")
    install("literal endpoint envelopes", literal)

    wide = table("d9-active-integer-endpoints.tsv") + table("d9-active-scaled-endpoints.tsv")
    install("coarse integer endpoint margins", verify_integer_endpoints(wide, cover))

    height = table("d9-height-inputs.tsv")
    check_d9_height.check_rows(height, cover, set(check_d9_height.DEFAULT))
    grouped = defaultdict(list)
    for row in height:
        grouped[int(row["band"])].append(check_d9_height.verify_row(row)[-1])
    install("scaled or fixed binary-height budgets", grouped)

    middle = compressed("d9-middle-inputs.json.gz")
    middle_cover = {i: tuple(int(cover[i][key]) for key in ("source_start", "source_stop"))
                    for i in check_d9_middle.INDICES}
    require(tuple(record["band"]["index"] for record in middle) == check_d9_middle.INDICES,
            "incorrect seven-band input")
    install("binary-height envelope with A8 readout", {
        record["band"]["index"]: [row[-1] for row in check_d9_middle.verify(record, middle_cover)[0]]
        for record in middle
    })

    terminal = {}
    for record in compressed("d9-terminal-inputs.json.gz"):
        band = record["band"]
        index = band["index"]
        require(index not in terminal and 126 <= index <= 181 and
                (band["start"], band["stop"]) ==
                tuple(int(cover[index][key]) for key in ("source_start", "source_stop")),
                ("incorrect terminal band", index))
        terminal[index] = [row[-1] for row in check_d9_terminal.verify_record(record)]
    install("terminal A8 and cofactor readout", terminal)

    require(set(result) == set(range(1, 182)), ("missing D9 bands", sorted(cover.keys() - result.keys())))
    headers = ("band", "score_start", "score_stop", "comparison", "minimum_margin_floor")
    rows = [
        (str(i), cover[i]["score_start"], cover[i]["score_stop"], kind, str(floor))
        for i, (kind, floor) in sorted(result.items())
    ]
    if report:
        with report.open("w", newline="") as output:
            writer = csv.writer(output, delimiter="\t", lineterminator="\n")
            writer.writerow(headers)
            writer.writerows(rows)
    recorded = [tuple(row[key] for key in headers) for row in table("d9-all-margins.tsv")]
    require(recorded == rows, "per-band D9 archive disagrees with recomputed margins")
    print("All 181 D9 bands passed their final directed margin comparisons.")
