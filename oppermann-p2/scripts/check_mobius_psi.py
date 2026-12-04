#!/usr/bin/env python3
"""Check one dyadic Chebyshev endpoint by the grouped Möbius formula."""

import argparse
from functools import cache
from math import isqrt
import os
from pathlib import Path

from check_joint_refined_family import BUILD, ROOT, SOURCE, audited, compile_module, put


CAP = 262144
OPTIONS = """
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
"""


def source(power, imports, declarations, section=""):
    namespace = f"OppermannP2.MobiusChebyshev.Anchor{power}{section}"
    prefix = "\n".join(f"import OppermannP2.Analytic.{name}" for name in imports)
    return prefix + f"\n\nnamespace {namespace}\n" + OPTIONS + "\n" + declarations + f"\nend {namespace}\n"


def bank_source(power):
    return source(power, ["MobiusMertensThrough262144", "MobiusMertensQuotientReplay"], f"""
def point : ℕ := 2^{power}
def large : Words := mertensQuotients% point, {CAP}, Base18.values
def read : ℕ → ℤ := quotientRead point {CAP} Base18.values large

theorem zero : read 0 = mertens 0 := by
  simpa only [read,quotientRead,ite_eq_left (by decide : 0 ≤ {CAP})] using
    (Base18.mertens_through262144 (n:=0) (by decide))

#print axioms zero
""")


def recurrence_batch(n, exclusive_end, work_limit):
    first = exclusive_end
    load = 0
    while first > 1:
        cost = 2*isqrt(n//(first-1))
        if load and load + cost > work_limit:
            break
        load += cost
        first -= 1
    return first


def recurrence_source(power, first, end, final):
    imports = [f"MobiusPsiBank{power}"]
    if end < final:
        imports.append(f"MobiusPsiRecurrences{power}From{end}")
    body = f"""
private theorem part : checkRecurrences point read {first} {end-first} = true :=
  mertensRecurrences% point, read, {first}, {end-first}

attribute [local irreducible] checkRecurrences

theorem recurrences_from{first} : checkRecurrences point read {first} {final-first} = true :=
"""
    if end == final:
        body += "  part\n"
    else:
        body += (f"  @checkRecurrences_join point read {first} {end-first} {final-end}"
                 f" part recurrences_from{end}\n")
    if first == 1:
        body += f"""
theorem quotients : ∀ k, 0<k → read (point/k)=mertens (point/k) :=
  read_of_checked_recurrences (n:=point) (cap:={CAP}) (small:=Base18.values) (large:=large)
    (fun _ bound => Base18.mertens_through262144 bound) recurrences_from1

#print axioms quotients
"""
    else:
        body += f"\n#print axioms recurrences_from{first}\n"
    return source(power, imports, body)


def psi_source(power, first, end, final):
    imports = [f"MobiusPsiRecurrences{power}From1", "MobiusPsiProposal"]
    start = "PsiCarry.start"
    correct = "(PsiCarry.start_correct zero)"
    if first:
        imports.append(f"MobiusPsiAnchor{power}Through{first}")
        start, correct = f"state{first}", f"correct{first}"
    body = f"""
def state{end} : PsiCarry := psiState% point, read, {end-first}, {start}

private theorem checked : PsiCarry.replay point read {end-first} {start} = state{end} := by
  decide +kernel

theorem correct{end} : (state{end}).Correct point read := by
  have exactState := PsiCarry.replay_correct (n:=point) (by decide) quotients {end-first} {correct}
  rwa [checked] at exactState
"""
    if end == final:
        body += f"""
theorem psi_close : |Chebyshev.psi ((2:ℝ)^{power})-(2:ℝ)^{power}| ≤ 16000 := by
  have result := PsiCarry.absolute_error (error:=16000) correct{end} (by decide)
    (by decide) (by decide)
  simpa only [point,Nat.cast_pow,Nat.cast_ofNat] using result

#print axioms psi_close
"""
    else:
        body += f"\n#print axioms correct{end}\n"
    return source(power, imports, body)


def cut_bank_source(power):
    return source(power, ["MobiusMertensThrough262144", "MobiusCutProposal"], f"""
def point : ℕ := 2^{power}
abbrev cap : ℕ := {CAP}
def mainStep := cutMain point cap Base18.values
def smallStep := cutSmall point cap Base18.values
def main0 : PsiCarry := ⟨cutAt point cap+1,0,0⟩
def small0 : PsiCarry := PsiCarry.start

theorem mainCorrect0 : MainCorrect point cap main0 := cutMain_start
theorem smallCorrect0 : SmallCorrect point cap small0 := cutSmall_start

theorem mainStable {{s : PsiCarry}} (start : MainCorrect point cap s) :
    MainCorrect point cap (mainStep s) :=
  cutMain_step (by decide) (by decide) (fun _ fit => Base18.mertens_through262144 fit) start

theorem smallStable {{s : PsiCarry}} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (smallStep s) :=
  cutSmall_step (by decide) (fun _ fit => Base18.mertens_through262144 fit) start

#print axioms mainStable
""", ".Cut")


def cut_batch_source(power, count_type, first, end, cached=False):
    imports = [f"MobiusPsiCut{power}Bank"]
    if first:
        imports.append(f"MobiusPsiCut{power}{count_type.capitalize()}Through{first}")
    proof = "  decide +kernel"
    if cached:
        imports.append(f"MobiusPsiCut{power}Excluded{end}")
        proof = f"""  change cutSmall point cap Base18.values small{first} = small{end}
  refine (cutSmall_of_excluded (k:={end}) (by decide) (by decide) (by decide +kernel) excluded{end}).trans ?_
  decide +kernel"""
    return source(power, imports, f"""
def {count_type}{end} : PsiCarry := cutState% {count_type}Step, {end-first}, {count_type}{first}

private theorem checked : walk {count_type}Step {end-first} {count_type}{first} = {count_type}{end} := by
{proof}

theorem {count_type}Correct{end} : {count_type.capitalize()}Correct point cap {count_type}{end} := by
  have exactState := walk_correct (step:={count_type}Step) (P:={count_type.capitalize()}Correct point cap)
    (fun {{s}} h => @{count_type}Stable s h) {end-first} {count_type}Correct{first}
  rwa [checked] at exactState

#print axioms {count_type}Correct{end}
""", ".Cut")


def prime_power(value):
    if value < 2:
        return False
    divisor = next((p for p in range(2, isqrt(value)+1) if value % p == 0), value)
    while value % divisor == 0:
        value //= divisor
    return value == 1


def cut_ranges(n, cut, maximum_work, isolated=()):
    start, load = 0, 0
    for k in range(1, cut+1):
        if k in isolated:
            if start < k-1:
                yield start, k-1
            yield k-1, k
            start, load = k, 0
            continue
        cost = 2*isqrt(n//k) if prime_power(k) else 1
        if load and load+cost > maximum_work:
            yield start, k-1
            start, load = k-1, 0
        load += cost
    if start < cut:
        yield start, cut


@cache
def mertens_proposal(top):
    """Supply candidate words for the kernel-checked short quotient chunks."""
    least, mobius, prefix = ([0] * (top+1) for _ in range(3))
    primes = []
    mobius[1] = prefix[1] = 1
    for i in range(2, top+1):
        if not least[i]:
            least[i], mobius[i] = i, -1
            primes.append(i)
        for p in primes:
            product = p*i
            if p > least[i] or product > top:
                break
            least[product] = p
            mobius[product] = 0 if p == least[i] else -mobius[i]
        prefix[i] = prefix[i-1] + mobius[i]
    return prefix


def excluded_declarations(n, cut, k, width):
    quotient = n//k
    first = cut//k+1
    prefix = mertens_proposal(CAP)
    value = 0
    states = [(first, value)]
    while first <= quotient:
        key = quotient//first
        next_ = quotient//key+1
        value += (next_-first)*prefix[key]
        first = next_
        states.append((first, value))
    rounds = len(states)-1
    scope = f"term{k}"
    declarations = [f"""
namespace {scope}

private def stepPoint : ℕ := point/{k}
private def beginState : IntegerCarry := ⟨cutAt point cap/{k}+1,0⟩
"""]
    for lo in range(0, rounds, width):
        hi = min(rounds, lo+width)
        start = f"state{lo}" if lo else "beginState"
        cursor, word = states[hi]
        declarations.append(f"""
private def state{hi} : IntegerCarry := ⟨{cursor},{word}⟩

private theorem step{hi} : IntegerCarry.advance stepPoint Base18.values {hi-lo} {start} = state{hi} := by
  decide +kernel

private theorem through{hi} : IntegerCarry.advance stepPoint Base18.values {hi} beginState = state{hi} :=
""")
        if lo:
            declarations.append(f"""  (IntegerCarry.advance_add stepPoint Base18.values {lo} {hi-lo} beginState).trans
    (by rw [through{lo},step{hi}])
""")
        else:
            declarations.append(f"  step{hi}\n")
    declarations.append(f"""
theorem excluded{k} : OppermannP2.MobiusChebyshev.excluded point cap Base18.values {k} = state{rounds}.value :=
  excluded_of_chunks (rounds:={rounds}) (by decide) through{rounds} (by decide)

end {scope}
""")
    return "".join(declarations), value


EXCLUDED_IMPORT = """
open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay
"""


def excluded_source(power, n, cut, k, width):
    declarations, value = excluded_declarations(n, cut, k, width)
    readout = f"""
theorem excluded{k} : OppermannP2.MobiusChebyshev.excluded point cap Base18.values {k} = {value} :=
  term{k}.excluded{k}

#print axioms excluded{k}
"""
    imports = [f"MobiusPsiCut{power}Bank", "MobiusQuotientChunks"]
    return source(power, imports, EXCLUDED_IMPORT + declarations + readout, ".Cut")


def cached_correction_source(power, n, cut, first, end, width):
    imports = [f"MobiusPsiCut{power}Bank", "MobiusQuotientChunks"]
    if first:
        imports.append(f"MobiusPsiCut{power}SmallThrough{first}")
    declarations = [EXCLUDED_IMPORT]
    branches, cases = [], []
    for k in range(first+1, end+1):
        if prime_power(k):
            tail, value = excluded_declarations(n, cut, k, width)
            declarations.append(tail)
            branches.append(f"  | {k} => {value}\n")
            cases.append(f"  · exact term{k}.excluded{k}\n")
        else:
            cases.append(f"  · exact ((by decide +kernel : ¬IsPrimePow {k}) power).elim\n")
    declarations.append("\nprivate def cacheWords : ℕ → ℤ\n" + "".join(branches) + "  | _ => 0\n")
    declarations.append(f"""
private theorem cache_valid (k : ℕ) (lo : {first+1}≤k) (hi : k≤{end}) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
""" + "".join(cases) + f"""
private def cachedStep := cutSmallCached point cap {first+1} {end} cacheWords

private theorem cachedStable {{s : PsiCarry}} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:={first+1}) (last:={end})
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small{end} : PsiCarry := cutState% cachedStep, {end-first}, small{first}

private theorem checked : walk cachedStep {end-first} small{first} = small{end} := by
  decide +kernel

theorem smallCorrect{end} : SmallCorrect point cap small{end} := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {{s}} h => @cachedStable s h) {end-first} smallCorrect{first}
  rwa [checked] at exactState

#print axioms smallCorrect{end}
""")
    return source(power, imports, "".join(declarations), ".Cut")


def run_cut(n, power, args, build):
    cut = n//(CAP+1)
    bank = f"MobiusPsiCut{power}Bank"
    build(bank, cut_bank_source(power), f"loaded the truncated sums for 2^{power}")
    if args.phase == "bank":
        return
    for first, end in cut_ranges(n, cut, args.recurrence_work, args.chunk_key):
        if args.stop_file is not None and args.stop_file.exists():
            return
        if args.cached_from is not None and args.cached_from <= first:
            batch = cached_correction_source(power, n, cut, first, end, args.inner_width)
        elif end in args.chunk_key:
            build(f"MobiusPsiCut{power}Excluded{end}", excluded_source(power, n, cut, end, args.inner_width),
                  f"checked the integer quotient chunks for prime power {end} at 2^{power}")
            batch = cut_batch_source(power, "small", first, end, cached=True)
        else:
            batch = cut_batch_source(power, "small", first, end)
        build(f"MobiusPsiCut{power}SmallThrough{end}", batch,
              f"checked the small-prime-power contribution through {end} for 2^{power}")
    if args.phase == "recurrences":
        return
    square = isqrt(n)
    finish = square + n//(square+1) - cut
    for first in range(0, finish, args.width):
        if args.stop_file is not None and args.stop_file.exists():
            return
        end = min(finish, first + args.width)
        build(f"MobiusPsiCut{power}MainThrough{end}", cut_batch_source(power, "main", first, end),
              f"checked {end} ordinary quotient blocks for 2^{power}")
    error = 16000 if power == 29 else 30000
    body = f"""
theorem psi_close : |Chebyshev.psi ((2:ℝ)^{power})-(2:ℝ)^{power}| ≤ {error} := by
  have result := cut_absolute_error (error:={error}) mainCorrect{finish} (by decide)
    smallCorrect{cut} (by decide) (by decide) (by decide)
  simpa only [point,Nat.cast_pow,Nat.cast_ofNat] using result

#print axioms psi_close
"""
    imports = [f"MobiusPsiCut{power}MainThrough{finish}", f"MobiusPsiCut{power}SmallThrough{cut}"]
    build(f"MobiusPsiCut{power}Verified", source(power, imports, body, ".Cut"),
          f"verified the two-sided Chebyshev error at 2^{power}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--power", type=int, choices=(29, 30), required=True)
    parser.add_argument("--recurrence-work", type=int, default=30000)
    parser.add_argument("--width", type=int, default=512)
    parser.add_argument("--phase", choices=("bank", "recurrences", "psi"), default="psi")
    parser.add_argument("--stop-file", type=Path)
    parser.add_argument("--fast-cut", action="store_true", help="cancel large Mertens terms before evaluation")
    parser.add_argument("--chunk-key", action="append", type=int, default=[], help="verify this prime power's tail in short chunks")
    parser.add_argument("--inner-width", type=int, default=256)
    parser.add_argument("--cached-from", type=int, help="use short integer chunks from this correction boundary")
    args = parser.parse_args()
    if args.recurrence_work < 1 or args.width < 1 or args.inner_width < 1:
        parser.error("both work limits must be positive")
    args.scratch.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    sibling = ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(sibling), env.get("LEAN_PATH", "")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"] = "1"

    def build(module, text, label):
        name = f"Analytic/{module}"
        src = SOURCE / f"{name}.lean"
        obj = BUILD / f"{name}.olean"
        log = args.scratch / f"{module}.log"
        put(src, text.encode())
        if obj.is_file() and log.is_file() and obj.stat().st_mtime_ns >= src.stat().st_mtime_ns:
            audited(log)
            return
        compile_module(name, log, env)
        audited(log)
        print(label, flush=True)

    power = args.power
    n = 2**power
    if not (BUILD / "Analytic/MobiusMertensThrough262144.olean").is_file():
        parser.error("first finish the direct Mertens prefix to 262144")
    if args.fast_cut:
        if any(k > n//(CAP+1) or not prime_power(k) for k in args.chunk_key):
            parser.error("an isolated key must be a prime power in the correction range")
        run_cut(n, power, args, build)
        return
    build(f"MobiusPsiBank{power}", bank_source(power), f"loaded the packed bank for 2^{power}")
    if args.phase == "bank":
        return
    finish = n//(CAP+1) + 1
    end = finish
    while end > 1:
        if args.stop_file is not None and args.stop_file.exists():
            return
        first = recurrence_batch(n, end, args.recurrence_work)
        build(f"MobiusPsiRecurrences{power}From{first}", recurrence_source(power, first, end, finish),
              f"checked Mertens recurrence indices [{first},{end-1}] for 2^{power}")
        end = first
    if args.phase == "recurrences":
        return
    root = isqrt(n)
    finish = root + n//(root+1)
    for first in range(0, finish, args.width):
        if args.stop_file is not None and args.stop_file.exists():
            return
        end = min(finish, first + args.width)
        build(f"MobiusPsiAnchor{power}Through{end}", psi_source(power, first, end, finish),
              f"checked Chebyshev words through quotient {end} for 2^{power}")


if __name__ == "__main__":
    main()
