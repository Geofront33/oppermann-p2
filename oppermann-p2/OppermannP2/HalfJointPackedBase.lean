import OppermannP2.HalfJointHard
import LegendreP2.GreavesFullSeedWords
import LegendreP2.SimdCachedOps
import LegendreP2.ProofNumeral
import Batteries.Tactic.OpenPrivate

/-! Read the verified period-2310 seed at the first joint row's offset. -/
namespace OppermannP2.HalfJoint.PackedBase

open LegendreP2 FiniteSieve
open FiniteSieve.Packed (Pair)
open FiniteSieve.Simd (Agrees wordTable words)
open SimdWords (digit drop mix digit_drop mix_get)
open Greaves (strideTable)
open Greaves.Wheel.Full.PackedSeed (fastUpper rowSeed startWords startWords_agrees)
open private fastUpper_eq digits_extend from LegendreP2.GreavesFullSeedWords
open Lean Elab Term

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

abbrev lo : ℕ := 13000
abbrev top : ℕ := (lo+639)/4
private abbrev offset : ℕ := 718
private abbrev split : ℕ := 3378

private def fastSeed : Table :=
  strideTable 4 (Greaves.Wheel.Full.seed (fun s=>fastUpper ((s:ℤ)-(lo-1:ℕ))))

private theorem fastSeed_eq : fastSeed = strideTable 4 (initial lo) := by
  simp only [fastSeed,initial,fastUpper_eq]

private def endLane (negative : Bool) : ℕ :=
  (List.range 32).foldr (fun j word =>
    (if negative then (-(fastSeed.neg (split+j))).toNat else (fastSeed.pos (split+j)).toNat) +
      (word <<< SimdWords.width)) 0

elab "firstJointEndWords%" : term => do
  return mkApp2 (mkConst ``Pair.mk)
    (LegendreP2.ProofNumeral.encode (endLane false) 1024)
    (LegendreP2.ProofNumeral.encode (endLane true) 1024)

private def tailPair : Pair := firstJointEndWords%

private theorem tail_checked : ∀ j : Fin 32,
    fastSeed.pos (split+j) = (digit tailPair.a j:ℤ) ∧
      fastSeed.neg (split+j) = -(digit tailPair.b j:ℤ) := by
  decide +kernel

def seedPair : Pair :=
  ⟨mix split (drop startWords.a offset) (Greaves.SoftRows.extendWord tailPair.a split),
    mix split (drop startWords.b offset) (Greaves.SoftRows.extendWord tailPair.b split)⟩

theorem seed_agrees : Agrees words top (strideTable 4 (initial lo)) seedPair := by
  intro i hi
  by_cases before : i<split
  · have prior := startWords_agrees (offset+i) (by unfold split offset at *; omega)
    have coord : ((4*(offset+i):ℕ):ℤ)-(Greaves.First.start+127:ℕ) =
        ((4*i:ℕ):ℤ)-(lo-1:ℕ) := by
      norm_num [offset,lo,Greaves.First.start,Nat.cast_add,Nat.cast_mul]
      ring
    simpa only [seedPair,mix_get,ite_eq_left before,digit_drop,
      strideTable,rowSeed,initial,Greaves.Wheel.Full.seed,coord,wordTable,words] using prior
  · have room : i-split<32 := by unfold split top lo at *; omega
    have eq : split+(i-split)=i := Nat.add_sub_of_le (le_of_not_gt before)
    have checked := tail_checked ⟨i-split,room⟩
    simpa only [seedPair,mix_get,ite_eq_right before,digits_extend,wordTable,words,fastSeed_eq,eq] using checked

#print axioms seed_agrees

def groupAt (i : ℕ) : Group :=
  Greaves.First.compressed (Greaves.First.cell (448+4*i) (452+4*i)).group

private theorem group_pos (i : ℕ) : 0 < (groupAt i).score := by
  change 0 < (452+4*i)/4
  omega

def masks := Simd.Cache.make (top+1)
def ops := Simd.Cache.words (top+1) masks

private theorem ops_eq : ops=words := (Simd.Cache.words_eq _).trans Simd.leanWords_eq

def replay (start : ℕ) : ℕ → Pair → Option Pair
  | 0, w => some w
  | k+1, w => (replay start k w).bind (Simd.stage ops top (groupAt (start+k)))

theorem replay_add (start a b : ℕ) (w : Pair) :
    replay start (a+b) w = (replay start a w).bind (replay (start+a) b) := by
  induction b with
  | zero => simp [replay]
  | succ b ih =>
    rw [Nat.add_succ,replay,ih,Option.bind_assoc]
    simp [replay,Nat.add_assoc]

theorem replay_join {a b e : ℕ} {seed middle output : Pair} (length : e=a+b)
    (left : replay 0 a seed=some middle) (right : replay a b middle=some output) :
    replay 0 e seed=some output := by
  rw [length,replay_add,Nat.zero_add,left]
  exact right

def fold (start : ℕ) : ℕ → Table → Table
  | 0, t => t
  | k+1, t => step Grid.Q top (groupAt (start+k)) (fold start k t)

theorem replay_agrees {start count : ℕ} {t : Table} {w result : Pair}
    (seed : Agrees words top t w) (verified : replay start count w=some result) :
    Agrees words top (fold start count t) result := by
  induction count generalizing result with
  | zero =>
    have eq : w=result := Option.some.inj verified
    rw [← eq]
    exact seed
  | succ k ih =>
    rw [replay,Option.bind_eq_some_iff] at verified
    obtain ⟨previous,state,check⟩ := verified
    exact Simd.stage_agrees Simd.words_correct (group_pos _) (ih state)
      (by simpa only [ops_eq] using check)

theorem fold_eq (count : ℕ) :
    fold 0 count (strideTable 4 (initial lo)) = compressedHard lo count := by
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [fold,ih]
    simp only [compressedHard,hardGroups,List.range_succ,List.map_append,
      List.foldl_append,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,groupAt,Nat.zero_add]

#print axioms replay_agrees

open Lean Meta Elab Term in
elab "jointBaseStage%" start:num count:num "from" input:term : term => do
  let expr ← elabTermAndSynthesize input (mkConst ``Pair)
  let rows ← unsafe evalExpr Pair (mkConst ``Pair) expr
  let some output := replay start.getNat count.getNat rows
    | throwError "joint hard recurrence rejected the candidate input"
  return mkApp2 (mkConst ``Pair.mk)
    (LegendreP2.ProofNumeral.encode output.a 1024)
    (LegendreP2.ProofNumeral.encode output.b 1024)

end OppermannP2.HalfJoint.PackedBase
