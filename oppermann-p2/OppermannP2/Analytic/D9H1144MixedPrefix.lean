import OppermannP2.Analytic.D9MixedRunRows
import OppermannP2.Analytic.D9PackedPowerBank1119Through1156
import OppermannP2.Analytic.D9CoarseProfiles1144

namespace OppermannP2.D9Terminal.H1144

open Finset BrunBudget D9CoarseProfile
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open LegendreP2.DyadicPrimeMass (Theta4)
open BrunMarkedAdapter (sieveSign)
open private D9Terminal.unitWeight from OppermannP2.Analytic.D9TerminalSpatial

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def raw0 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 115 8
private def raw1 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 123 8
private def raw2 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 131 8
private def raw3 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 139 8
private def raw4 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 147 8
private def raw5 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 155 8
private def raw6 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 163 8
private def raw7 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 171 8
private def raw8 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 179 8
private def raw9 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 187 8
private def raw10 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 195 8
private def raw11 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 203 8
private def raw12 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 211 8
private def raw13 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 219 8
private def raw14 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 227 8
private def raw15 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 235 8
private def raw16 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 243 8
private def raw17 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 251 8
private def raw18 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 259 8
private def raw19 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 267 8
private def raw20 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 275 8
private def raw21 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 283 8
private def raw22 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 291 8
private def raw23 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 299 8
private def raw24 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 307 8
private def raw25 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 315 8
private def raw26 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 323 8
private def raw27 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 331 8
private def raw28 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 339 8
private def raw29 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 347 8
private def raw30 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 355 8
private def raw31 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 363 8
private def raw32 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 371 8
private def raw33 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 379 8
private def raw34 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 387 8
private def raw35 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 395 8
private def raw36 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 403 8
private def raw37 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 411 8
private def raw38 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 419 8
private def raw39 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 427 8
private def raw40 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 435 8
private def raw41 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 443 8
private def raw42 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 451 8
private def raw43 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 459 8
private def raw44 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 467 8
private def raw45 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 475 8
private def raw46 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 483 8
private def raw47 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 491 8
private def raw48 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 499 8
private def raw49 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 507 8
private def raw50 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 515 8
private def raw51 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 523 8
private def raw52 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 531 8
private def raw53 : Array (Array (Array ℕ)) := runRows% "data/d9-coarse-1144.mixed-prefix.tsv" 539 4

private def block : ℕ → Array (Array (Array ℕ))
  | 0 => raw0
  | 1 => raw1
  | 2 => raw2
  | 3 => raw3
  | 4 => raw4
  | 5 => raw5
  | 6 => raw6
  | 7 => raw7
  | 8 => raw8
  | 9 => raw9
  | 10 => raw10
  | 11 => raw11
  | 12 => raw12
  | 13 => raw13
  | 14 => raw14
  | 15 => raw15
  | 16 => raw16
  | 17 => raw17
  | 18 => raw18
  | 19 => raw19
  | 20 => raw20
  | 21 => raw21
  | 22 => raw22
  | 23 => raw23
  | 24 => raw24
  | 25 => raw25
  | 26 => raw26
  | 27 => raw27
  | 28 => raw28
  | 29 => raw29
  | 30 => raw30
  | 31 => raw31
  | 32 => raw32
  | 33 => raw33
  | 34 => raw34
  | 35 => raw35
  | 36 => raw36
  | 37 => raw37
  | 38 => raw38
  | 39 => raw39
  | 40 => raw40
  | 41 => raw41
  | 42 => raw42
  | 43 => raw43
  | 44 => raw44
  | 45 => raw45
  | 46 => raw46
  | 47 => raw47
  | 48 => raw48
  | 49 => raw49
  | 50 => raw50
  | 51 => raw51
  | 52 => raw52
  | 53 => raw53
  | _ => #[]

def prefixRuns (i : ℕ) : List RunReceipt :=
  let k := i - 115
  (((block (k/8))[k%8]?.getD #[]).map RunReceipt.decode).toList

def prefixCost (i : ℕ) : ℕ := ((prefixRuns i).map RunReceipt.debit).sum

def mixedCut (i : ℕ) : ℕ := (level i+3)/4 - 15

private noncomputable def checkLead (start count : ℕ) : Bool :=
  (List.range' start count).all (fun i => decide (30 ≤ (level i+3)/4) &&
    RunReceipt.checkPrefix Registry1119Through1156.packedPrice physicalProfile i 4572 (level i)
      (mixedCut i) (prefixRuns i) 0)

private theorem appendLead {start left right : ℕ} (first : checkLead start left = true)
    (second : checkLead (start+left) right = true) : checkLead start (left+right) = true := by
  unfold checkLead at *
  rw [← List.range'_append_1,List.all_append,first,second]
  rfl

private theorem checked0 : checkLead 115 8 = true := by decide +kernel
private theorem checked1 : checkLead 123 8 = true := by decide +kernel
private theorem lead1 : checkLead 115 16 = true := appendLead checked0 checked1
private theorem checked2 : checkLead 131 8 = true := by decide +kernel
private theorem lead2 : checkLead 115 24 = true := appendLead lead1 checked2
private theorem checked3 : checkLead 139 8 = true := by decide +kernel
private theorem lead3 : checkLead 115 32 = true := appendLead lead2 checked3
private theorem checked4 : checkLead 147 8 = true := by decide +kernel
private theorem lead4 : checkLead 115 40 = true := appendLead lead3 checked4
private theorem checked5 : checkLead 155 8 = true := by decide +kernel
private theorem lead5 : checkLead 115 48 = true := appendLead lead4 checked5
private theorem checked6 : checkLead 163 8 = true := by decide +kernel
private theorem lead6 : checkLead 115 56 = true := appendLead lead5 checked6
private theorem checked7 : checkLead 171 8 = true := by decide +kernel
private theorem lead7 : checkLead 115 64 = true := appendLead lead6 checked7
private theorem checked8 : checkLead 179 8 = true := by decide +kernel
private theorem lead8 : checkLead 115 72 = true := appendLead lead7 checked8
private theorem checked9 : checkLead 187 8 = true := by decide +kernel
private theorem lead9 : checkLead 115 80 = true := appendLead lead8 checked9
private theorem checked10 : checkLead 195 8 = true := by decide +kernel
private theorem lead10 : checkLead 115 88 = true := appendLead lead9 checked10
private theorem checked11 : checkLead 203 8 = true := by decide +kernel
private theorem lead11 : checkLead 115 96 = true := appendLead lead10 checked11
private theorem checked12 : checkLead 211 8 = true := by decide +kernel
private theorem lead12 : checkLead 115 104 = true := appendLead lead11 checked12
private theorem checked13 : checkLead 219 8 = true := by decide +kernel
private theorem lead13 : checkLead 115 112 = true := appendLead lead12 checked13
private theorem checked14 : checkLead 227 8 = true := by decide +kernel
private theorem lead14 : checkLead 115 120 = true := appendLead lead13 checked14
private theorem checked15 : checkLead 235 8 = true := by decide +kernel
private theorem lead15 : checkLead 115 128 = true := appendLead lead14 checked15
private theorem checked16 : checkLead 243 8 = true := by decide +kernel
private theorem lead16 : checkLead 115 136 = true := appendLead lead15 checked16
private theorem checked17 : checkLead 251 8 = true := by decide +kernel
private theorem lead17 : checkLead 115 144 = true := appendLead lead16 checked17
private theorem checked18 : checkLead 259 8 = true := by decide +kernel
private theorem lead18 : checkLead 115 152 = true := appendLead lead17 checked18
private theorem checked19 : checkLead 267 8 = true := by decide +kernel
private theorem lead19 : checkLead 115 160 = true := appendLead lead18 checked19
private theorem checked20 : checkLead 275 8 = true := by decide +kernel
private theorem lead20 : checkLead 115 168 = true := appendLead lead19 checked20
private theorem checked21 : checkLead 283 8 = true := by decide +kernel
private theorem lead21 : checkLead 115 176 = true := appendLead lead20 checked21
private theorem checked22 : checkLead 291 8 = true := by decide +kernel
private theorem lead22 : checkLead 115 184 = true := appendLead lead21 checked22
private theorem checked23 : checkLead 299 8 = true := by decide +kernel
private theorem lead23 : checkLead 115 192 = true := appendLead lead22 checked23
private theorem checked24 : checkLead 307 8 = true := by decide +kernel
private theorem lead24 : checkLead 115 200 = true := appendLead lead23 checked24
private theorem checked25 : checkLead 315 8 = true := by decide +kernel
private theorem lead25 : checkLead 115 208 = true := appendLead lead24 checked25
private theorem checked26 : checkLead 323 8 = true := by decide +kernel
private theorem lead26 : checkLead 115 216 = true := appendLead lead25 checked26
private theorem checked27 : checkLead 331 8 = true := by decide +kernel
private theorem lead27 : checkLead 115 224 = true := appendLead lead26 checked27
private theorem checked28 : checkLead 339 8 = true := by decide +kernel
private theorem lead28 : checkLead 115 232 = true := appendLead lead27 checked28
private theorem checked29 : checkLead 347 8 = true := by decide +kernel
private theorem lead29 : checkLead 115 240 = true := appendLead lead28 checked29
private theorem checked30 : checkLead 355 8 = true := by decide +kernel
private theorem lead30 : checkLead 115 248 = true := appendLead lead29 checked30
private theorem checked31 : checkLead 363 8 = true := by decide +kernel
private theorem lead31 : checkLead 115 256 = true := appendLead lead30 checked31
private theorem checked32 : checkLead 371 8 = true := by decide +kernel
private theorem lead32 : checkLead 115 264 = true := appendLead lead31 checked32
private theorem checked33 : checkLead 379 8 = true := by decide +kernel
private theorem lead33 : checkLead 115 272 = true := appendLead lead32 checked33
private theorem checked34 : checkLead 387 8 = true := by decide +kernel
private theorem lead34 : checkLead 115 280 = true := appendLead lead33 checked34
private theorem checked35 : checkLead 395 8 = true := by decide +kernel
private theorem lead35 : checkLead 115 288 = true := appendLead lead34 checked35
private theorem checked36 : checkLead 403 8 = true := by decide +kernel
private theorem lead36 : checkLead 115 296 = true := appendLead lead35 checked36
private theorem checked37 : checkLead 411 8 = true := by decide +kernel
private theorem lead37 : checkLead 115 304 = true := appendLead lead36 checked37
private theorem checked38 : checkLead 419 8 = true := by decide +kernel
private theorem lead38 : checkLead 115 312 = true := appendLead lead37 checked38
private theorem checked39 : checkLead 427 8 = true := by decide +kernel
private theorem lead39 : checkLead 115 320 = true := appendLead lead38 checked39
private theorem checked40 : checkLead 435 8 = true := by decide +kernel
private theorem lead40 : checkLead 115 328 = true := appendLead lead39 checked40
private theorem checked41 : checkLead 443 8 = true := by decide +kernel
private theorem lead41 : checkLead 115 336 = true := appendLead lead40 checked41
private theorem checked42 : checkLead 451 8 = true := by decide +kernel
private theorem lead42 : checkLead 115 344 = true := appendLead lead41 checked42
private theorem checked43 : checkLead 459 8 = true := by decide +kernel
private theorem lead43 : checkLead 115 352 = true := appendLead lead42 checked43
private theorem checked44 : checkLead 467 8 = true := by decide +kernel
private theorem lead44 : checkLead 115 360 = true := appendLead lead43 checked44
private theorem checked45 : checkLead 475 8 = true := by decide +kernel
private theorem lead45 : checkLead 115 368 = true := appendLead lead44 checked45
private theorem checked46 : checkLead 483 8 = true := by decide +kernel
private theorem lead46 : checkLead 115 376 = true := appendLead lead45 checked46
private theorem checked47 : checkLead 491 8 = true := by decide +kernel
private theorem lead47 : checkLead 115 384 = true := appendLead lead46 checked47
private theorem checked48 : checkLead 499 8 = true := by decide +kernel
private theorem lead48 : checkLead 115 392 = true := appendLead lead47 checked48
private theorem checked49 : checkLead 507 8 = true := by decide +kernel
private theorem lead49 : checkLead 115 400 = true := appendLead lead48 checked49
private theorem checked50 : checkLead 515 8 = true := by decide +kernel
private theorem lead50 : checkLead 115 408 = true := appendLead lead49 checked50
private theorem checked51 : checkLead 523 8 = true := by decide +kernel
private theorem lead51 : checkLead 115 416 = true := appendLead lead50 checked51
private theorem checked52 : checkLead 531 8 = true := by decide +kernel
private theorem lead52 : checkLead 115 424 = true := appendLead lead51 checked52
private theorem checked53 : checkLead 539 4 = true := by decide +kernel
private theorem lead53 : checkLead 115 428 = true := appendLead lead52 checked53

private theorem leadAt {i : ℕ} (hi : i ∈ Ico 115 543) :
    30 ≤ (level i+3)/4 ∧
      RunReceipt.checkPrefix Registry1119Through1156.packedPrice physicalProfile i 4572 (level i)
        (mixedCut i) (prefixRuns i) 0 = true := by
  have test := List.all_eq_true.mp lead53 i (List.mem_range'_1.mpr (mem_Ico.mp hi))
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using test

theorem lead_level {i : ℕ} (hi : i ∈ Ico 115 543) : 30 ≤ (level i+3)/4 :=
  (leadAt hi).1

/-- The entire prefix uses only endpoint certificates that the old registry
already priced, now with longer runs that share each endpoint. -/
theorem prefix_sound_at_1144 {i n A : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A = n^2 ∨ A = n*(n+1)) (height : (2:ℕ)^4576 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 115 543) :
    (∑ r ∈ Ico 0 (mixedCut i), |halfTentRectangle n A (moduliInBit anchor (level i) r)
      (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)| /
        Real.sqrt ((n:ℝ)^2+2*n)) ≤ heightDecay 4572 4576 * value (prefixCost i) := by
  refine (RunReceipt.checkPrefix_sound_height Registry1119Through1156.packedPrice_eq
    Registry1119Through1156.checked physicalProfile (L:=1143) (H:=1144) (leadAt hi).2
    theta (by decide : 160 ≤ anchor.cutoff) (show i ∈ anchor.bits from hi)
    hn side (by decide) height ?_).2
  intro r hr
  have fit := lead_level hi
  exact modulus_count anchor (by decide) (show r < (level i+3)/4-2 by unfold lastBit at hr; omega)
    (by omega : level i ≤ 4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

#print axioms prefix_sound_at_1144

end OppermannP2.D9Terminal.H1144
