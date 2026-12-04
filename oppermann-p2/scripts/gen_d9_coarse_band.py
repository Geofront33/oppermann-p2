#!/usr/bin/env python3
"""Quote a finite D9 band using a checked ordinary Rosser support profile."""

import argparse
from collections import defaultdict
from math import isqrt
import mmap
from pathlib import Path
from struct import iter_unpack

from gen_terminal_1837_spatial import exponents, fraction, power_word, product, root_word, upper_div
from gen_d9_power_registry import lean_source, registry_for_height
from gen_terminal_bands import (
    ANALYTIC, LEAN, PROJECT, Q, Band, emit_numbers, emit_pairs, prime_mass_prefix,
    replace_proof_block, substitute_integers,
)
from gen_terminal_cutoffs import emit_aligned


def sqrt_ceiling(x):
    r = isqrt(x)
    return r + (r * r < x)


def rectangle_quote(mode, shift, i, r, a, density):
    prime = fraction(1001, 690*i)
    joint = product(prime, density)
    lag = 0
    if mode == 0:
        u = 8*(i+r)-a
        x, y = power_word(u, 8), power_word(u, 4)
        word = product(joint, min(x, upper_div(200*y,99)))
        return (mode,x,y,0,0,0,0),word,(0,0,0,0,0)
    p, t = (i,r) if mode in (2,4) else (r,i)
    shift = shift if mode in (3,4) else p
    u, v, w = exponents(a,p,t,shift)
    x, y, z = power_word(u,8), power_word(v,32), power_word(w,32)
    length = power_word(shift-p,1)
    powers = (x,y,z,length)
    x = upper_div(255*x,100)
    outer = root_word(joint)
    if mode in (1,2):
        factor = root_word(prime if mode == 2 else density)
        quarter_root = root_word(factor)
        word = product(outer,
            x + product(factor,upper_div(66*y,10)) +
            product(quarter_root,upper_div(2782*z,100)))
        roots = (outer,factor,quarter_root,0,0)
    else:
        alpha, beta = fraction(4,15), fraction(4,3)
        if mode == 4:
            lag = power_word(-shift,8)
            alpha = min(alpha,upper_div(min(fraction(200,69*shift),Q)*385,1000))
            beta = min(beta,lag+fraction(1600,207*shift))
        alpha_root = root_word(alpha)
        beta_root = root_word(beta)
        y = upper_div(972*product(alpha_root,y),100)
        z = upper_div(2620*product(beta_root,z),100)
        length_root = root_word(Q+length)
        norm_root = sqrt_ceiling(x*x+y*y+z*z)
        word = product(outer,product(length_root,norm_root))
        roots = (outer,alpha_root,beta_root,length_root,norm_root)
    return (mode,shift,*powers,lag),word,roots


def rectangle(mode, shift, i, r, a, density):
    powers, word, _ = rectangle_quote(mode,shift,i,r,a,density)
    return powers,word


def checked_inputs(band, anchor, levels, choices, profiles):
    by_bit = defaultdict(list)
    all_words = []
    for line in choices.read_text().splitlines():
        i, j, r, mode, shift, _, _ = map(int,line.split())
        if i not in range(band.first_bit,band.split) or levels[i-band.first_bit] != j:
            raise ValueError(f"inconsistent Rosser level at bit {i}")
        by_bit[i].append((r,mode,shift))
    norm = fraction(248*band.z,400)
    charges = []
    for i in range(band.first_bit,band.split):
        j = levels[i-band.first_bit]
        q = (j+3)//4
        choices = by_bit[i]
        if [r for r,_,_ in choices] != list(range(q-2)):
            raise ValueError(f"missing rectangle at bit {i}")
        skip = min(q-2,max(0,(anchor-1)//2+1-(i+22)))
        charge = skip*product(norm,1)
        for r,mode,shift in choices[skip:]:
            density = fraction(623,1000) if r >= 15 else Q
            if q-r <= 15:
                density = min(density,profiles[q-r][j])
            data, word = rectangle(mode,shift,i,r,4*anchor,density)
            all_words.append(" ".join(map(str,(i,*data)))+"\n")
            charge += product(norm,word)
        charges.append(product(fraction(band.y-max(band.z,4*i),band.y),charge))
    return "".join(all_words), charges


def range_checks(start, end, width):
    chunks = []
    for idx, at in enumerate(range(start,end,width)):
        size = min(width,end-at)
        accumulated = at+size-start
        chunks.append(f"private theorem group{idx} : checkBlock {at} {size} = true := by decide +kernel")
        proof = "group0" if idx == 0 else f"joinChecks through{idx-1} group{idx}"
        chunks.append(f"private theorem through{idx} : checkBlock {start} {accumulated} = true := {proof}")
    return "\n\n".join(chunks), (end-start-1)//width


def shape_records(methods, band):
    offsets = [0]
    payload = bytearray()
    active = band.first_bit
    for line in methods.splitlines():
        i, mode, shift, *_ = map(int, line.split())
        if i < active or i >= band.split:
            raise ValueError(f"out-of-order rectangle shape at bit {i}")
        while active < i:
            offsets.append(len(payload)//5)
            active += 1
        payload.append(mode)
        payload.extend((shift if mode in (3, 4) else 0).to_bytes(4, "little"))
    while active < band.split:
        offsets.append(len(payload)//5)
        active += 1
    header = [band.split-band.first_bit, *offsets]
    return b"".join(value.to_bytes(4, "little") for value in header) + payload


def method_module(band, anchor, changes, shared_powers=False, power_registry=None):
    geometry = (ANALYTIC/"D9CoarseGeometry901.lean").read_text()
    geometry = substitute_integers(geometry,changes)
    geometry = geometry.replace(f"{band.start}/2+1-(i+22)",f"({anchor}-1)/2+1-(i+22)")
    blocks = list(range(band.first_bit,band.split,8))
    words = [
        f"private def input{k} : Array (Array (Array ℕ)) := coarseMethodWords% "
        f"{low-band.first_bit if shared_powers else low} {min(8,band.split-low)}"
        for k,low in enumerate(blocks)
    ]
    lookup = "\n".join(f"  | {k} => input{k}" for k in range(len(blocks)))
    words.append(f"private def methodWords : ℕ → Array (Array (Array ℕ))\n{lookup}\n  | _ => #[]")
    geometry = replace_proof_block(geometry,"private def input0","def skip","\n".join(words))
    geometry = geometry.replace("methodWords[k/8]?.getD #[]","methodWords (k/8)")
    checks,last = range_checks(band.first_bit,band.split,64 if shared_powers else 4)
    geometry = replace_proof_block(geometry,"private theorem group0","theorem method_checked",checks)
    geometry = geometry.replace("List.all_eq_true.mp through20",f"List.all_eq_true.mp through{last}")
    if shared_powers:
        registry = f"Registry{power_registry or band.start}"
        geometry = replace_proof_block(geometry,"open Lean Elab Term in","private def input0","")
        geometry = geometry.replace("coarseMethodWords% ",
            f'packedShapeRows% "data/d9-coarse-{band.start}.methods.bin" ')
        geometry = geometry.replace("Array (Array (Array ℕ))", "Array ℕ")
        geometry = geometry.replace("import OppermannP2.Analytic.D9CoarseCheck",
            f"import OppermannP2.Analytic.D9CoarsePackedShapes\nimport OppermannP2.Analytic.BrunPower{registry}")
        geometry = replace_proof_block(geometry,"def readMethod","private theorem joinChecks",f"""private def rowWords (i : ℕ) : ℕ :=
  let k := i-{band.first_bit}
  (methodWords (k/8))[k%8]?.getD 0

def methodAt (i r : ℕ) : Method :=
  packedMethodAt {registry}.entries {registry}.lookup (rowWords i) (skip i) i r {4*anchor}

theorem methodAt_early {{i r : ℕ}} (inside : r < skip i) : methodAt i r=.early :=
  packedMethodAt_early inside (min_le_right _ _)

theorem skip_fits (i : ℕ) : skip i ≤ lastBit (level i)+1 := min_le_left _ _

private def checkBlock (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => decide (9 ≤ level i)""")
        geometry = replace_proof_block(geometry,"theorem method_checked","#print axioms method_checked",f"""theorem method_checked {{i : ℕ}} (hi : i∈Ico {band.first_bit} {band.split}) :
    9 ≤ level i ∧ ∀ r∈Icc 0 (lastBit (level i)), (methodAt i r).valid i r {4*anchor} := by
  have inside : i∈List.range' {band.first_bit} {band.split-band.first_bit} := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact ⟨of_decide_eq_true (List.all_eq_true.mp through{last} i inside),
    fun r _ => packedMethodAt_valid {registry}.checked {registry}.lookup _ _ i r _⟩""")
    return geometry


def budget_with_early_prefix(text):
    text = text.replace("(methodRow i).method", "(methodAt i)")
    text = text.replace("markedWord anchor i (level i) (densityWord i) (methodAt i)",
        "markedWordWithEarly anchor i (level i) (skip i) (densityWord i) (methodAt i)")
    return text.replace("  obtain ⟨valid, choices⟩ := method_checked hi",
        "  rw [spatial, markedWordWithEarly_eq (skip_fits i) (fun _ inside => methodAt_early inside)]\n"
        "  obtain ⟨valid, choices⟩ := method_checked hi")


def budget_module(band, changes, charges, batch_size=16, shared_powers=False):
    text = substitute_integers((ANALYTIC/"D9CoarseBudget901.lean").read_text(),changes)
    if shared_powers:
        text = budget_with_early_prefix(text)
    chunks = []
    total = 0
    for at in range(0,len(charges),batch_size):
        first = band.first_bit+at
        batch = charges[at:at+batch_size]
        word = sum(batch)
        chunks.append(f"private theorem markedGroup{at} : spatialGroup {first} {len(batch)}={word} := by decide +kernel")
        previous = f"through{at-batch_size}" if at else "(by simp only [Ico_self,sum_empty])"
        chunks.append(f"""private theorem through{at} : (∑ i∈Ico {band.first_bit} {first+len(batch)},spatial i)={total+word} :=
  @append_spatial {first} {len(batch)} {total} {word} {previous} (by decide) markedGroup{at}""")
        total += word
    chunks.append(f"""theorem spatial_total_exact : (∑ i∈Ico {band.first_bit} {band.split},spatial i)={total} :=
  through{at}""")
    text = replace_proof_block(text,"private theorem markedGroup0","theorem spatial_total :", "\n\n".join(chunks))
    return text


def budget_shards(band, text, charges, batch_size, shard_size, first_size=None):
    name = band.start
    namespace = f"OppermannP2.D9Terminal.H{name}"
    base = text[:text.index("private theorem append_spatial")]
    base = base.replace("private noncomputable def spatialGroup", "noncomputable def spatialGroup")
    base = base.replace("private theorem spatialGroup_eq", "theorem spatialGroup_eq")
    base += """theorem join_spatial_words {start mid stop x y : ℕ}
    (left : start ≤ mid) (right : mid ≤ stop)
    (low : (∑ i∈Ico start mid,spatial i)=x) (high : (∑ i∈Ico mid stop,spatial i)=y) :
    (∑ i∈Ico start stop,spatial i)=x+y := by
  rw [← sum_Ico_consecutive spatial left right,low,high]

theorem append_spatial_words {start mid count x y : ℕ}
    (left : start ≤ mid) (low : (∑ i∈Ico start mid,spatial i)=x)
    (high : spatialGroup mid count=y) : (∑ i∈Ico start (mid+count),spatial i)=x+y :=
  join_spatial_words left (Nat.le_add_right _ _) low ((spatialGroup_eq mid count).trans high)

"""
    yield f"D9CoarseBudgetCore{name}", base + f"#print axioms spatial_sound\n\nend {namespace}\n"

    stem = f"D9CoarseBudgetPart{name}"
    imports = []
    joins = []
    accumulated = 0
    first_size = first_size or shard_size
    sections = [(0, first_size), *((start, start+shard_size)
                 for start in range(first_size,len(charges),shard_size))]
    for index, (start, stop) in enumerate(sections):
        module = f"{stem}P{index}"
        imports.append(f"import OppermannP2.Analytic.{module}")
        words = charges[start:stop]
        first = band.first_bit+start
        proofs = [f"import OppermannP2.Analytic.D9CoarseBudgetCore{name}",
            f"namespace {namespace}", "open Finset", "set_option maxRecDepth 50000",
            "set_option Elab.async false", "set_option maxHeartbeats 0"]
        total = 0
        for offset in range(0,len(words),batch_size):
            low = first+offset
            batch = words[offset:offset+batch_size]
            end = low+len(batch)
            word = sum(batch)
            previous = f"through{offset-batch_size}" if offset else "(by simp only [Ico_self,sum_empty])"
            proofs.append(f"private theorem part{offset} : spatialGroup {low} {len(batch)}={word} := by decide +kernel")
            proofs.append(f"""private theorem through{offset} : (∑ i∈Ico {first} {end},spatial i)={total+word} :=
  @append_spatial_words {first} {low} {len(batch)} {total} {word} (by decide) {previous} part{offset}""")
            total += word
        last = first+len(words)
        proofs += [f"theorem spatial_part{index} : (∑ i∈Ico {first} {last},spatial i)={total} := through{offset}",
                   f"#print axioms spatial_part{index}",f"end {namespace}"]
        yield module, "\n\n".join(proofs)+"\n"
        if index == 0:
            joins.append(f"private theorem spatial_through0 : (∑ i∈Ico {first} {last},spatial i)={total} := spatial_part0")
        else:
            joins.append(f"""private theorem spatial_through{index} : (∑ i∈Ico {band.first_bit} {last},spatial i)={accumulated+total} :=
  @join_spatial_words {band.first_bit} {first} {last} {accumulated} {total} (by decide) (by decide)
    spatial_through{index-1} spatial_part{index}""")
        accumulated += total
    footer = text[text.index("theorem spatial_total :"):]
    final = [*imports, f"namespace {namespace}", "open Finset", *joins,
             f"theorem spatial_total_exact : (∑ i∈Ico {band.first_bit} {band.split},spatial i)={accumulated} := spatial_through{index}", footer]
    yield f"D9CoarseBudget{name}", "\n\n".join(final)


def generate(args):
    band = Band(args.start,args.end,args.cutoff,args.mark,args.step,args.top)
    anchor = args.anchor
    if band.start == 901:
        raise ValueError("height 901 supplies the checked source used as a template")
    if not anchor <= band.start < band.end:
        raise ValueError("expected anchor ≤ start < end")
    a8 = args.a8
    profile_name = "CompactWidth" if args.compact_profile else "Width"
    profile = f"{profile_name}{args.width}Cutoff{band.z}"
    profiles = {
        c+2: list(map(int,(args.profiles/f"{profile}Channel{c}.txt").read_text().splitlines()))
        for c in range(1,14)
    }
    levels = [j for j, in iter_unpack("<H",args.levels.read_bytes())][:band.split-band.first_bit]
    if len(levels) != band.split-band.first_bit or max(levels) >= args.width:
        raise ValueError("invalid level count or width")
    methods, charges = checked_inputs(band,anchor,levels,args.choices,profiles)
    cap = sum(charges)
    with args.d3.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        with memoryview(mm).cast("Q") as d3:
            refunds = band.refunds(d3,prime_mass_prefix(212),212)
    mark_dir = args.profiles/"levels"
    mark_dir.mkdir(exist_ok=True)
    (mark_dir/f"terminal-{band.start}.levels").write_bytes(args.levels.read_bytes()[:2*len(levels)])
    harmonic = band.harmonic(a8,mark_dir)
    name = band.start
    common = {
        1860:name,1883:band.end,751:band.z,3672:band.y,187:band.first_bit,897:band.split,
        7440:4*name,7444:band.score,130440308840:sum(refunds),8415559599086:sum(harmonic),
    }
    changes = {
        901:name,906:band.end,364:band.z,1765:band.y,91:band.first_bit,421:band.split,
        330:len(levels),3604:4*anchor,3608:band.score,131776367502:sum(refunds),
        8240551610966:sum(harmonic),1932:args.width,
    }
    module = f"TerminalAlignedH{name}"
    (LEAN/"HalfTableHighD3Stages"/f"{module}.lean").write_text(emit_aligned(band.bank_low,band.bank_high,module))
    (ANALYTIC/f"D9TerminalPairs{name}.lean").write_text(emit_pairs(band,refunds,common))
    numbers = emit_numbers(band,harmonic,common,str(cap))
    numbers = numbers.replace(f"import TerminalSpatialReplay.D9TerminalSpatialInput{name}",
        f"import OppermannP2.Analytic.D9CoarseLevels{name}")
    numbers = numbers.replace(f"from TerminalSpatialReplay.D9TerminalSpatialInput{name}",
        f"from OppermannP2.Analytic.D9CoarseLevels{name}")
    if args.reuse is not None:
        ref = f"OppermannP2.D9Terminal.H{args.reuse}"
        numbers = numbers.replace(f"import OppermannP2.Analytic.D9CoarseLevels{name}",
                                  f"import OppermannP2.Analytic.D9TerminalNumbers{args.reuse}")
        numbers = "\n".join(line for line in numbers.splitlines()
                            if not line.startswith("open private levelsData"))
        numbers = replace_proof_block(numbers,"open Lean Elab Term","def spatialLimit",f"""abbrev level := {ref}.level
noncomputable abbrev snapshot := {ref}.snapshot
noncomputable abbrev harmonic := {ref}.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run {band.z}=some snapshot :=
  {ref}.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := {ref}.level_fit i
theorem harmonic_exact : (∑ i∈Ico {band.first_bit} {band.split},harmonic i)={sum(harmonic)} :=
  {ref}.harmonic_exact""")
    (ANALYTIC/f"D9TerminalNumbers{name}.lean").write_text(numbers)
    if args.reuse is None:
        (PROJECT/"data"/f"d9-coarse-{name}.methods.tsv").write_text(methods)
        level_text = f"""import OppermannP2.Analytic.D9TerminalSpatial

namespace OppermannP2.D9Terminal.H{name}

def anchor : Anchor := ⟨{anchor},{band.z},{band.y}⟩
private def levelsData : Array ℕ := #[{", ".join(map(str,levels))}]
def level (i : ℕ) : ℕ := levelsData[i-{band.first_bit}]?.getD 0

end OppermannP2.D9Terminal.H{name}
"""
        (ANALYTIC/f"D9CoarseLevels{name}.lean").write_text(level_text)
        if args.shared_powers:
            if args.power_registry is None:
                _, registry = registry_for_height(name)
                (ANALYTIC/f"BrunPowerRegistry{name}.lean").write_text(lean_source(name,registry))
            (PROJECT/"data"/f"d9-coarse-{name}.methods.bin").write_bytes(shape_records(methods,band))
        (ANALYTIC/f"D9CoarseGeometry{name}.lean").write_text(
            method_module(band,anchor,changes,args.shared_powers,args.power_registry))
        profile_text = substitute_integers((ANALYTIC/"D9CoarseProfiles901.lean").read_text(),changes)
        profile_text = profile_text[profile_text.index("import OppermannP2.Analytic.D9CoarseGeometry"):]
        profile_text = f"import CoarseProfileReplay.{profile}\n"+profile_text
        profile_text = replace_proof_block(profile_text,"def physicalProfile","private theorem all_levels_fit",
            f"abbrev physicalProfile := CoarseProfileReplay.{profile}.profile")
        profile_text = replace_proof_block(profile_text,"  interval_cases s","#print axioms physical_support",
            f"  exact CoarseProfileReplay.{profile}.bound theta low high fit")
        (ANALYTIC/f"D9CoarseProfiles{name}.lean").write_text(profile_text)
        batch_size = 4 if args.shared_powers else 16
        budget = budget_module(band,changes,charges,batch_size,args.shared_powers)
        if args.budget_shard_marks:
            for mod, source in budget_shards(band,budget,charges,batch_size,args.budget_shard_marks):
                (ANALYTIC/f"{mod}.lean").write_text(source)
        else:
            (ANALYTIC/f"D9CoarseBudget{name}.lean").write_text(budget)
    proof = substitute_integers((ANALYTIC/"D9CoarseVerified901.lean").read_text(),changes)
    proof = replace_proof_block(proof,"theorem integer_margin","theorem verified_height","")
    if anchor < name:
        proof = proof.replace("  have lower :",f"""  have refundLower : 2^{4*name}≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show {4*name}≤4*h by omega)).trans raw
  have lower :""")
        proof = proof.replace("exact refund_read large left anchored", "exact refund_read large left refundLower")
    if args.reuse is not None:
        proof = proof.replace(f"import OppermannP2.Analytic.D9CoarseBudget{name}",f"""import OppermannP2.Analytic.D9CoarseBudget{args.reuse}
import OppermannP2.Analytic.D9TerminalNumbers{name}""")
        proof = proof.replace("open Finset FineD9",f"""open Finset FineD9
open H{args.reuse} (spatial spatial_total spatial_sound)""")
    proof = proof[:proof.index("theorem verified_through")]+f"""theorem verified {{n : ℕ}} (lo : 2^{name}≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^{band.end}) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H{name}
"""
    (ANALYTIC/f"D9CoarseVerified{name}.lean").write_text(proof)
    print(name,band.end,anchor,band.z,band.y,sum(harmonic),cap,sum(refunds),len(levels))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("start","end","anchor","cutoff","mark","step","top","width"):
        parser.add_argument(f"--{name}",type=int,required=True)
    for name in ("a8","d3","profiles","levels","choices"):
        parser.add_argument(f"--{name}",type=Path,required=True)
    parser.add_argument("--reuse",type=int,help="height of a checked band with the same analytic anchor")
    parser.add_argument("--compact-profile", action="store_true",
                        help="read the profile using checked compact reciprocal coefficients")
    parser.add_argument("--shared-powers", action="store_true",
                        help="verify distinct powers once and use the registry for rectangle shapes")
    parser.add_argument("--power-registry", help="suffix of an existing shared Lean power registry")
    parser.add_argument("--budget-shard-marks", type=int, default=0,
                        help="bound the number of marked bits checked in one Lean module")
    args = parser.parse_args()
    if args.budget_shard_marks < 0:
        parser.error("--budget-shard-marks must be nonnegative")
    if args.power_registry and (not args.shared_powers or
        not (ANALYTIC/f"BrunPowerRegistry{args.power_registry}.lean").is_file()):
        parser.error("--power-registry requires --shared-powers and an existing Lean registry")
    generate(args)


if __name__ == "__main__":
    main()
