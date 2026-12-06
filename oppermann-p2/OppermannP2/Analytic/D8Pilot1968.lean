import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark48
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark52
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark56
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark60
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark64
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark68
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark72
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark76
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark80
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark84
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark88
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark92
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark96
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark100
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark104
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark108
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark112
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark116
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark120
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark124
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark128
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark132
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark136
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark140
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark144
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark148
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark152
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark156
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark160
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark164
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark168
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark172
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark176
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark180
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark184
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark188
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark192
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark196
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark200
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark204
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark208
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark212
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark216
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark220
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark224
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark228
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark232
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark236
import OppermannP2.Analytic.AdaptiveD9CompactBand1968Through1972.Mark240
import OppermannP2.Analytic.AdaptiveD9BandMarked
import OppermannP2.Analytic.BrunPowerRegistryCompact1968Through1972
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared1972.Readout192
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared1971.Readout192
import OppermannP2.FiniteIntervalReceipts

/-! Mark and gross inputs of the first low D8 pilot that pays the old
marker price. A replacement refund can be supplied independently of
the generated pair choices and physical refund files. -/

namespace OppermannP2.D8Pilot1968

open Finset LegendreP2
open AdaptiveD9CompactBand1968Through1972
open AdaptiveD9CompactRows.MarkersAt192 (markerBank)
open HalfTable (Bounds Table scale quarterPrefix halfTableVolume)
open SievePointwise (dyadicSquareDebit refund halfSupport)
open AdaptiveD9CompactMarkerBank.AtCutoff (bandMarkWordWithLag band_marker_with_lag)
open HalfTable.Packed.AdaptiveD9CompactD3
open BrunBudget.RegistryCompact1968Through1972 (entries lookup)
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

theorem allMark (i : ℕ) (lo : 48 ≤ i) (hi : i < 241) : MarkCondition i := by
  have accepted : OppermannP2.FiniteIntervalReceipts.Ranges MarkCondition 48 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] :=
    .cons mark_48 (.cons mark_52 (.cons mark_56 (.cons mark_60 (.cons mark_64 (.cons mark_68 (.cons mark_72 (.cons mark_76 (.cons mark_80 (.cons mark_84 (.cons mark_88 (.cons mark_92 (.cons mark_96 (.cons mark_100 (.cons mark_104 (.cons mark_108 (.cons mark_112 (.cons mark_116 (.cons mark_120 (.cons mark_124 (.cons mark_128 (.cons mark_132 (.cons mark_136 (.cons mark_140 (.cons mark_144 (.cons mark_148 (.cons mark_152 (.cons mark_156 (.cons mark_160 (.cons mark_164 (.cons mark_168 (.cons mark_172 (.cons mark_176 (.cons mark_180 (.cons mark_184 (.cons mark_188 (.cons mark_192 (.cons mark_196 (.cons mark_200 (.cons mark_204 (.cons mark_208 (.cons mark_212 (.cons mark_216 (.cons mark_220 (.cons mark_224 (.cons mark_228 (.cons mark_232 (.cons mark_236 (.cons mark_240 (.nil _)))))))))))))))))))))))))))))))))))))))))))))))))
  exact accepted.atIndex lo hi

def localHeight (k : Fin 4) : ℕ := 1968+k.val
def trim (k : Fin 4) : ℕ := 963+k.val/2

def K (k : Fin 4) : ℕ :=
  if localHeight k%2=0 then 3977-Shared1972.Readout.shift (localHeight k)
  else 3973-Shared1971.Readout.shift (localHeight k)

def tables (k : Fin 4) (v : ℕ) : Table :=
  if localHeight k%2=0 then fun b s => Shared1972.Readout192.tables v b (Shared1972.Readout.shift (localHeight k)+s)
  else fun b s => Shared1971.Readout192.tables v b (Shared1971.Readout.shift (localHeight k)+s)

theorem table_sound {n A : ℕ} (hn : 2^48 ≤ n) (k : Fin 4)
    (height : 2^(localHeight k) ≤ (n^2+2*n)^4) (v : ℕ) (fit : v ∈ Icc 192 252) :
    Bounds 0 n A (K k) (quarterPrefix v) (tables k v) := by
  have area : (n+1)^2-1=n^2+2*n := by
    rw [show (n+1)^2=n^2+2*n+1 by ring,Nat.add_sub_cancel]
  rw [←area] at height
  have index := k.isLt
  by_cases even : localHeight k%2=0
  · simp only [K,tables,ite_eq_left even]
    exact Shared1972.Readout192.translated hn (by unfold localHeight; omega) height v fit
  · simp only [K,tables,ite_eq_right even]
    exact Shared1971.Readout192.translated hn (by unfold localHeight; omega) height v fit

def markedForOn (power : ℤ→ℕ) (k : Fin 4) (i : ℕ) : Option WeightedFirstMarkedData.Column → ℕ
  | none => FineD9.markedBitWords (tables k 192) 0 192 (trim k) i
  | some col => bandMarkWordWithLag true markerBank power (localHeight k) (trim k) i col

def markedFor (power : ℤ→ℕ) (k : Fin 4) (i : ℕ) : ℕ := markedForOn power k i (columns i)

def marked : Fin 4 → ℕ → ℕ := markedFor (BrunBudget.registryWord entries lookup)

theorem markedFor_eq (power : ℤ→ℕ) (k : Fin 4) (i : ℕ) {selectedCol : Option WeightedFirstMarkedData.Column}
    (found : columns i=selectedCol) : markedFor power k i=markedForOn power k i selectedCol :=
  congrArg (markedForOn power k i) found

theorem parameters : ∀ k : Fin 4, 192 < trim k ∧ 2*trim k ≤ localHeight k+1 ∧
    localHeight k+1 < 3*trim k ∧ localHeight k+1 ≤ 192+2*trim k ∧ 0 < K k ∧ 4*trim k < K k ∧
    (trim k-1)/4 ≤ 240 := by decide +kernel

attribute [local irreducible] columns markerBank entries lookup tables markedFor

set_option maxHeartbeats 1000000 in
theorem marked_none (power : ℤ→ℕ) {n A : ℕ} (hn : 2^48 ≤ n) (k : Fin 4)
    (h : 2^(localHeight k) ≤ (n^2+2*n)^4) (i : ℕ) (hi : i ∈ Icc 48 ((trim k-1)/4))
    (plan : columns i=none) : AdaptiveD9VariableMarked.MarkerBound 192 (trim k) n A i (markedFor power k i) := by
  obtain ⟨zy, _, _, _, _, live, _⟩ := parameters k
  have readout : markedFor power k i = FineD9.markedBitWords (tables k 192) 0 192 (trim k) i := markedFor_eq power k i plan
  have actual : AdaptiveD9VariableMarked.MarkerBound 192 (trim k) n A i
      (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i) :=
    FineD9.markedBitWords_sound CompactThetaCount.theta4 (by omega) (by decide) zy hi
      (by simpa only [Nat.zero_add] using live) (table_sound hn k h 192 (by decide))
  exact Eq.mp (congrArg (AdaptiveD9VariableMarked.MarkerBound 192 (trim k) n A i) readout.symm) actual

set_option maxHeartbeats 1000000 in
theorem marked_some (power : ℤ→ℕ) (certificates : ∀ m, BrunBudget.PowerWord m 32 (power m))
    {n A : ℕ} (hn : 2^48 ≤ n) (k : Fin 4)
    (hA : A=n^2 ∨ A=n*(n+1)) (h : 2^(localHeight k) ≤ (n^2+2*n)^4)
    (i : ℕ) (hi : i ∈ Icc 48 ((trim k-1)/4)) (col : WeightedFirstMarkedData.Column)
    (plan : columns i=some col) :
    AdaptiveD9VariableMarked.MarkerBound 192 (trim k) n A i (markedFor power k i) := by
  obtain ⟨zy, _, _, _, _, _, last⟩ := parameters k
  have lower := (mem_Icc.mp hi).1
  have upper := (mem_Icc.mp hi).2.trans last
  have readout : markedFor power k i = bandMarkWordWithLag true markerBank power (localHeight k) (trim k) i col :=
    markedFor_eq power k i plan
  have shape_eq : MarkCondition i = AdaptiveD9CompactMarkerBank.AtCutoff.GeometryChecked markerBank 1968 i col :=
    congrArg (fun selectedCol => match selectedCol with
      | none => True
      | some c => AdaptiveD9CompactMarkerBank.AtCutoff.GeometryChecked markerBank 1968 i c) plan
  have shape := Eq.mp shape_eq (allMark i lower (by omega : i < 241))
  have np : 40001 ≤ n := (by decide : 40001 ≤ 2^48).trans hn
  have actual := band_marker_with_lag true markerBank certificates (a₀:=1968) (a:=localHeight k)
    (Y:=trim k) (i:=i) np hA h (by unfold localHeight; omega) zy hi (by omega) col shape
  exact Eq.mp (congrArg (AdaptiveD9VariableMarked.MarkerBound 192 (trim k) n A i) readout.symm) actual

/-- The actual final interval reduction for the low pilot. The two
remaining inputs are the analytic D8 refund and its integral margin. -/
theorem holdsAt_of_refund (power : ℤ → ℕ) (certified : ∀ m, BrunBudget.PowerWord m 32 (power m))
    (credit : Fin 4 → ℕ)
    (credit_sound : ∀ (k : Fin 4) (n A : ℕ), 2^48 ≤ n →
      2^(localHeight k) ≤ (n^2+2*n)^4 → (A=n^2 ∨ A=n*(n+1)) →
      (credit k:ℝ)*trim k*halfTableVolume n 192 ≤ (scale:ℝ)*
        ∑ m ∈ halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 192),
          halfTent n A m*refund (localHeight k+1:ℕ) (trim k) m)
    (positive : ∀ k : Fin 4, (0:ℤ) <
      ((scale-tables k 192 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) -
      (∑ i ∈ Icc 48 ((trim k-1)/4),
        min (markedFor power k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i):ℕ) -
      dyadicSquareDebit (localHeight k) 192 scale + credit k)
    {n : ℕ} (lo : 2^1968 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1972) : HoldsAt n := by
  have hn := WeightedFirstMarked.enough48
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1956 ≤ 1968)).trans lo)
  have np : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans hn
  refine AdaptiveD9Band.holdsAt CompactThetaCount.theta4 (a:=1968) (count:=4) (z:=192)
    np (by decide) lo hi trim K (fun _ => 0) (fun _ => 0) credit (fun k => tables k 192)
    (markedFor power) ?_ ?_ ?_ ?_ positive
  · intro k
    obtain ⟨zy, low, high, compat, live, liveMark, _⟩ := parameters k
    exact ⟨zy, low, high, compat, le_rfl, live, by simpa only [Nat.zero_add] using liveMark⟩
  · intro k h A _
    exact table_sound hn k h 192 (by decide)
  · intro k h A ha i hi
    have hA : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert, mem_singleton] using ha
    cases plan : columns i with
    | none => exact marked_none power hn k h i hi plan
    | some col => exact marked_some power certified hn k hA h i hi col plan
  · intro k h A ha
    exact credit_sound k n A hn h (by simpa only [mem_insert, mem_singleton] using ha)

def pilotCredit (k : Fin 4) : ℕ := #[315206560634,317472478900,317003933059,319708816033][k.val]!

def pilotMark (k : Fin 4) : ℕ := #[8710014383467,8701835987066,8711815970621,8704575380845][k.val]!

def pilotGross (k : Fin 4) : ℕ := #[8395400145557,8386330957274,8395919424482,8386858824558][k.val]!

theorem pilotGross_eq (k : Fin 4) :
    (scale-tables k 192 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale=pilotGross k := by
  unfold tables
  fin_cases k
  · change (scale-HalfTable.Packed.read Shared1972.Through193.row104 false 2)*
      FineD9.initialWord 1969 963/scale=8395400145557
    decide +kernel
  · change (scale-HalfTable.Packed.read Shared1971.Through193.row104 false 1)*
      FineD9.initialWord 1970 963/scale=8386330957274
    decide +kernel
  · change (scale-HalfTable.Packed.read Shared1972.Through193.row104 false 1)*
      FineD9.initialWord 1971 964/scale=8395919424482
    decide +kernel
  · change (scale-HalfTable.Packed.read Shared1971.Through193.row104 false 0)*
      FineD9.initialWord 1972 964/scale=8386858824558
    decide +kernel

/-- The pilot reduces to a lower bound on the new common refund and an
upper bound on the unchanged marked sum. The four remaining budget
comparisons reuse the kernel-computed gross term. -/
theorem holdsAt_pilot (power : ℤ → ℕ) (certified : ∀ m, BrunBudget.PowerWord m 32 (power m))
    (credit_sound : ∀ (k : Fin 4) (n A : ℕ), 2^48 ≤ n →
      2^(localHeight k) ≤ (n^2+2*n)^4 → (A=n^2 ∨ A=n*(n+1)) →
      (pilotCredit k:ℝ)*trim k*halfTableVolume n 192 ≤ (scale:ℝ)*
        ∑ m ∈ halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 192),
          halfTent n A m*refund (localHeight k+1:ℕ) (trim k) m)
    (marker_check : ∀ k : Fin 4, ∑ i ∈ Icc 48 ((trim k-1)/4),
        min (markedFor power k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i) ≤ pilotMark k)
    {n : ℕ} (lo : 2^1968 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1972) : HoldsAt n := by
  apply holdsAt_of_refund power certified pilotCredit credit_sound _ lo hi
  intro k
  rw [pilotGross_eq]
  have upper : (∑ i ∈ Icc 48 ((trim k-1)/4),
      min (markedFor power k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i):ℕ) ≤
        pilotMark k := marker_check k
  have margin : (0:ℤ) < (pilotGross k:ℤ)-pilotMark k-dyadicSquareDebit (localHeight k) 192 scale+pilotCredit k := by
    have finite : ∀ k : Fin 4, (0:ℤ) < (pilotGross k:ℤ)-pilotMark k-
        dyadicSquareDebit (localHeight k) 192 scale+pilotCredit k := by decide +kernel
    exact finite k
  have intUpper : ((∑ i ∈ Icc 48 ((trim k-1)/4),
      min (markedFor power k i) (FineD9.markedBitWords (tables k 192) 0 192 (trim k) i):ℕ):ℤ) ≤
        pilotMark k := by exact_mod_cast upper
  omega

#print axioms holdsAt_of_refund
#print axioms holdsAt_pilot

end
end OppermannP2.D8Pilot1968
