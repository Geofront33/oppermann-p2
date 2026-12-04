module

public import LegendreP2.ScoredSievePartial
public import LegendreP2.DyadicWideModel

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.ScoredSieve.Model
open Rosser.Groups Rosser.Groups.VectorWords Rosser.Groups.ModelBank DyadicRosserSchedule
open FiniteSieve.SimdWords

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def levels : ℕ := 28252

open Lean Elab Term in
elab "scorePeaks% " data:term : term => do
  let .lit (.strVal s)←elabTerm data (some (mkConst ``String)) | throwError "expected stage peaks"
  let mut xs:=#[0]
  for l in s.trimAscii.toString.splitOn "\n" do
    let some [v,k]:=(l.splitOn " ").mapM String.toNat? | throwError "malformed score peak"
    unless v==xs.size do throwError "nonconsecutive score"
    xs:=xs.push k
  unless xs.size==6370 do throwError "missing final score"
  return toExpr xs

def peaks : Array ℕ := scorePeaks% (include_str ".."/"dyadic-data"/"scored-sieve-peaks.rows")
def spec : Parameters := ⟨levels,widePacket,fun v _=>peaks[v]?.getD 0,fun _=>0⟩
def zero : Words := ⟨0,0⟩
def run (v : ℕ) := segment spec 0 0 zero v
def state (v : ℕ) : Words := (run v).getD zero

private theorem prior {Z v : ℕ} {w : Words} (h : run Z=some w) (le : v≤Z) :
    run v=some (state v) := by
  change segment spec 0 0 zero Z=some w at h
  rw [←Nat.add_sub_of_le le,segment_append] at h
  cases e : run v with
  | none=>change segment spec 0 0 zero v=none at e;rw [e] at h;contradiction
  | some t=>simp [state,e]

private theorem step {Z v : ℕ} {w : Words} (h : run Z=some w) (lt : v<Z) :
    column (widePacket (v+1)) levels (v+1) (spec.peak (v+1) 0) 0 (state v) true=some (state (v+1)) := by
  have next:=prior h (v:=v+1) (by omega)
  change (run v).bind _=some (state (v+1)) at next
  rw [prior h lt.le] at next
  simpa [zero_add,Parameters.advance,spec] using next

/-- A certified terminal word bounds both signs of the real, partially
filled last prime group at every earlier score. -/
theorem physical {Z j : ℕ} {w : Words} (bt : DusartReduction.ButheTheta2)
    (theta : DyadicPrimeMass.Theta4) (done_ : run Z=some w) (cap : Z≤8192)
    {v : ℕ} (lim : v≤Z) (hj : j<levels) (b : Bool) (x : ℝ) :
    relative (atThreshold v x) b j≤frac ((state v).cell levels b j) := by
  apply partial_of_replay bt theta cap (fun z=>(state z).cell levels) _ lim hj
  intro u lt sign t ht
  have sound:=(packet_and_skip_to_8192 bt theta ((Nat.succ_le_of_lt lt).trans cap)).1
  have next:=step done_ lt
  rcases eq_or_ne ((widePacket (u+1)).ell 1) 0 with empty|active
  · have e:=column_skip empty next
    simp only [errorFloorFor,if_pos empty,e,le_refl]
  · have h:=column_get (b:=sign) sound.base (by omega) active next ht (Or.inl rfl)
    simpa [errorFloorFor,active,noClip] using h

theorem advance {v n : ℕ} {w t : Words} (before : run v=some w)
    (block : segment spec 0 v w n=some t) : run (v+n)=some t := by
  unfold run
  rw [segment_append]
  change (run v).bind _=_
  rw [before]
  simpa only [zero_add,Option.bind_some] using block

end LegendreP2.ScoredSieve.Model
