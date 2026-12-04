#!/usr/bin/env python3
"""Group generated D9 endpoint equations into one Lean module without changing proofs.

Example (under the project's usual LEAN_PATH):
  python3 -B scripts/batch_d9_endpoint_checks.py /tmp/PairBatch.lean path/Pair414.lean path/Pair432.lean
  lake env lean -j1 -M7900 -o /tmp/PairBatch.olean /tmp/PairBatch.lean

Use only fresh paths. Do not import the original chunk modules and their batch
in the same dependency graph: the batch deliberately preserves theorem names.
"""
import argparse
from pathlib import Path
import re


MODULE = re.compile(
    r"import (?P<dep>[\w.]+\.EndpointComputations)\n\n"
    r"namespace (?P<ns>[\w.]+)\n\n"
    r"(?P<opts>(?:set_option [^\n]+\n)+)\n"
    r"(?P<body>.+?)\nend (?P=ns)\n?", re.S
)
PROOF = re.compile(r"theorem (endpoint\w+) : [^\n]+ := by\n  decide \+kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("chunks", nargs="+", type=Path)
    parser.add_argument("--audit", action="store_true", help="print transitive axioms for every emitted theorem")
    args = parser.parse_args()
    key = None
    bodies, names = [], []
    for path in args.chunks:
        match = MODULE.fullmatch(path.read_text(encoding="utf-8"))
        if not match:
            parser.error(f"{path}: not a generated endpoint module")
        dep, ns, opts, body = (match[field] for field in ("dep", "ns", "opts", "body"))
        if key is None:
            key = (dep, ns, opts)
        if key != (dep, ns, opts):
            parser.error(f"{path}: compilation context differs")
        blocks = re.split(r"\n\n+", body.strip())
        for block in blocks:
            proof = PROOF.fullmatch(block)
            if not proof:
                parser.error(f"{path}: unsupported declaration; no file written")
            name = proof[1]
            if name in names:
                parser.error(f"{path}: duplicate theorem {name}")
            names.append(name)
        bodies.extend(blocks)
    dep, ns, opts = key
    with args.output.open("x", encoding="utf-8") as out:
        out.write(f"import {dep}\n\nnamespace {ns}\n\n{opts}\n")
        out.write("\n\n".join(bodies) + "\n\n")
        if args.audit:
            out.write("".join(f"#print axioms {name}\n" for name in names) + "\n")
        out.write(f"end {ns}\n")
    print(f"{len(args.chunks)} chunks, {len(names)} unchanged kernel proofs: {args.output}")


if __name__ == "__main__":
    main()
