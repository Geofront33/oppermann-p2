import OppermannP2.HalfTableHighD3Stages.HighSmall352
import OppermannP2.HalfTableQuarterStrideStages

/-! Extract the low physical window from the already checked wide
small-prime table. The shift is the physical address for height 1983. -/

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.QuarterSeed

open LegendreP2 Lean Meta Elab Command
open FiniteSieve.SimdWords (drop digit digit_drop)
open private readStageRow from OppermannP2.HalfTablePackedStages
open private declareRow declareCheck from OppermannP2.HalfTablePackedTrace

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def selectSuffix (offset count : ℕ) (w : Rows) : Rows :=
  selectRows count (drop w.1 offset,drop w.2 offset)

private theorem read_suffix (w : Rows) (offset count j : ℕ) (fit : j < count) (b : Bool) :
    read (selectSuffix offset count w) b j = read w b (offset+4*j) := by
  cases b <;> simp only [selectSuffix,selectRows,read,lane,ite_false,ite_true,Bool.false_eq_true,
    Prod.fst,Prod.snd,selectFourth_digit _ fit,digit_drop]

elab "checkQuarterSuffix% " offset:num ", " count:num ", " input:term : command => liftTermElabM do
  let source ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let seen ← readStageRow source
  let ns ← getCurrNamespace
  let target ← declareRow (.str ns "output") (selectSuffix offset.getNat count.getNat seen)
  let proofType := mkApp3 (mkConst ``selectSuffix) (mkRawNatLit offset.getNat) (mkRawNatLit count.getNat) source
  discard <| declareCheck (.str ns "selected") proofType target (← mkEqRefl target)

checkQuarterSuffix% 24914, 1000, HighSmall352.output

private theorem wide_sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^1983 ≤ ((n+1)^2-1)^4) :
    Bounds 24914 n A 28913 (quarterPrefix 88) (read HighSmall352.output) := by
  have raw := seed_bounds (left:=A) hn (by decide : 1983 ≤ 14432) height
    (by decide : 0+28913 ≤ 2*14432+49) (by decide : 0 ≤ 2*(14432-1983)+16) HighSeed.seedChecked
  have seeded : Bounds 24914 n A 28913 (smallPrefix CompletePrimes.limit 56) (read HighSeed.seedRow) := by
    rw [smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)]
    exact raw
  have base := runSmall_sound le_rfl seeded HighSmall352.through
  rwa [show 56+296=352 by decide,smallWide_join] at base

theorem sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^1983 ≤ ((n+1)^2-1)^4) :
    Bounds 0 n A 3997 (quarterPrefix 88) (expandQuarter output) := by
  intro d s hd encoded inside
  let k := (s+3)/4
  have fit : k < 1000 := by unfold k; omega
  have addr : s ≤ 4*k := by unfold k; omega
  have found := encoded.trans (Nat.pow_le_pow_right (by decide : 0 < 2) addr)
  have pr : d^16*2^24914 ≤ 2^(24914+4*k) := by
    rw [Nat.add_comm 24914,pow_add]
    exact Nat.mul_le_mul_right _ (by simpa only [pow_zero,mul_one] using found)
  have physical := wide_sound (A:=A) hn height d (24914+4*k) hd pr (by omega)
  have relate (b : Bool) : expandQuarter output b s = read HighSmall352.output b (24914+4*k) := by
    rw [←selected]
    exact read_suffix _ _ _ _ fit b
  rw [relate false,relate true]
  exact physical

#print axioms sound

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.QuarterSeed
