#!/usr/bin/env python3
"""Assemble checked rough-15 rows using only the mass and marked-prefix inputs."""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re

from check_joint_refined_family import BUILD, ROOT, SOURCE, audited, compile_module, put


@dataclass(frozen=True)
class Row:
    lower: int
    upper: int
    stages: int
    has_mass_proof: bool

    @property
    def module(self):
        return f"HalfJointImplicitBandRow{self.lower}"

    @property
    def namespace(self):
        return f"OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row{self.lower}"


def row_chain(first, last, require_objects):
    rows = []
    while first < last:
        module = f"HalfJointImplicitBandRow{first}"
        source = SOURCE / f"{module}.lean"
        if not source.is_file() or (require_objects and not (BUILD / f"{module}.olean").is_file()):
            raise ValueError(f"missing checked score row at {first}")
        text = source.read_text()
        finish = re.search(r"def physical : Band\.Row geometry := ⟨(\d+),",text)
        stage = re.search(r"^import OppermannP2\.HalfJointImplicitReplayThrough(\d+)$",text,re.M)
        if finish is None or stage is None:
            raise ValueError(f"unexpected row declaration in {source}")
        upper = int(finish[1])
        if not first<upper<=last:
            raise ValueError(f"row at {first} does not fit the requested endpoint {last}")
        rows.append(Row(first,upper,int(stage[1]),"\ntheorem certified_of_mass " in text))
        first=upper
    return rows


def row_lemma(row):
    name = row.namespace
    trace = f"Prefix{row.stages}.traceThrough{row.stages}"
    return f'''private theorem row{row.lower} (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {{n : ℕ}} (score : InFiniteScore {row.lower} {row.upper} n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass {name}.physical massBound prefixError
    (states:={trace}.state) (picked:={name}.picked) (price:={name}.price)
    score Prefix{row.stages}.trace_started ?_ {name}.rough_checked
    {name}.marks_checked ?_ {name}.checked {name}.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using {trace}.step j hj
  · intro k
    unfold {name}.price
    rw [Nat.mul_div_cancel_left _ (by decide)]
'''


def tranche_source(origin, rows, prefix=None):
    last = rows[-1].upper
    name = f"implicit_mass_{origin}_through_{last}"
    imports = [f"import OppermannP2.{r.module}" for r in rows]
    if prefix is not None:
        imports.insert(0,f"import OppermannP2.HalfJointImplicitMassThrough{prefix}")
    lines = imports + ["", "namespace OppermannP2.HalfJoint.ImplicitJoint", "",
                      "open HalfGreaves (MarkPrefixBound)", "open ImplicitGroups (MassEdgeBound)",
                      "", "set_option Elab.async false", "set_option maxRecDepth 60000",
                      "set_option maxHeartbeats 0", "set_option exponentiation.threshold 100000", ""]
    for row in rows:
        if not row.has_mass_proof:
            lines += [f"open private {row.namespace}.checked from OppermannP2.{row.module}", ""]
            lines += [row_lemma(row)]
    lines += [f"theorem {name} (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {{n : ℕ}}",
              f"    (score : InFiniteScore {origin} {last} n) : HoldsAt n := by"]
    lower = "score.1"
    if prefix is not None:
        condition = f"before{prefix}"
        lines += [f"  by_cases {condition} : (n+1)^128 ≤ 2^{prefix}",
                  f"  · exact implicit_mass_{origin}_through_{prefix} massBound prefixError ⟨score.1,{condition}⟩"]
        lower = f"(lt_of_not_ge {condition}).le"
    for row in rows[:-1]:
        condition = f"before{row.upper}"
        proof = f"{row.namespace}.certified_of_mass" if row.has_mass_proof else f"row{row.lower}"
        lines += [f"  by_cases {condition} : (n+1)^128 ≤ 2^{row.upper}",
                  f"  · exact {proof} massBound prefixError ⟨{lower},{condition}⟩"]
        lower = f"(lt_of_not_ge {condition}).le"
    final = rows[-1]
    proof = f"{final.namespace}.certified_of_mass" if final.has_mass_proof else f"row{final.lower}"
    lines += [f"  exact {proof} massBound prefixError ⟨{lower},score.2⟩", "",
              f"#print axioms {name}", "", "end OppermannP2.HalfJoint.ImplicitJoint", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--low", type=int, required=True)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--resume-at", type=int)
    parser.add_argument("--rows-per-module", type=int, default=12)
    parser.add_argument("--emit-only", action="store_true")
    args = parser.parse_args()
    first = args.low if args.resume_at is None else args.resume_at
    if not args.low<=first<args.through or args.rows_per_module<1:
        parser.error("expected a nonempty scored range and a positive module size")
    rows = row_chain(first,args.through,not args.emit_only)
    args.scratch.mkdir(parents=True,exist_ok=True)
    env = os.environ.copy()
    sibling = ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(sibling),env.get("LEAN_PATH","")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"] = "1"
    prefix = None if args.resume_at is None else first
    for offset in range(0,len(rows),args.rows_per_module):
        tranche = rows[offset:offset+args.rows_per_module]
        endpoint = tranche[-1].upper
        module = f"HalfJointImplicitMassThrough{endpoint}"
        put(SOURCE / f"{module}.lean",tranche_source(args.low,tranche,prefix).encode())
        if not args.emit_only:
            log = args.scratch / f"{module}.log"
            compile_module(module,log,env)
            audited(log)
            print(f"checked anchored mass coverage [{args.low},{endpoint}]",flush=True)
        prefix=endpoint


if __name__=="__main__":
    main()
