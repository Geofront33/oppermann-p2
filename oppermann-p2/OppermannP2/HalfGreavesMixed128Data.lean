import OppermannP2.HalfGreavesMixedFamily
import OppermannP2.HalfGreavesRow38Data
import OppermannP2.HalfGreavesMixedRow39Data
import OppermannP2.HalfGreavesMixedRow40Data
import OppermannP2.HalfGreavesMixedRow41Data
import OppermannP2.HalfGreavesMixedRow42Data
import OppermannP2.HalfGreavesMixedRow43Data

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open FullExact (Row Valid edgeAt PacketMargin packetCount)
open Reduced (Z)

private def rowAt (i : Fin 6) : Row :=
  let lo := 11776+128*i.val
  ⟨lo,lo+128,12,40⟩

private theorem row_valid (i : Fin 6) : Valid (rowAt i) := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rowAt, edgeAt, Z] <;> omega

private def extraAt (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | _ => 7

def profile : Profile 6 where
  row := rowAt
  extra := extraAt
  span := 128
  valid := row_valid
  bits := fun _ => rfl
  span_eq := by intro i; simp [rowAt]
  extra_le := by decide +kernel

def bounds : SubpacketBound.Bounds 6 := fun i =>
  match i.val with
  | 0 => OppermannP2.HalfGreaves.MixedPhysical.Row38.bounds
  | 1 => MixedRow39.bounds
  | 2 => MixedRow40.bounds
  | 3 => MixedRow41.bounds
  | 4 => MixedRow42.bounds
  | _ => MixedRow43.bounds

noncomputable def check (c : ℕ) : Bool := checkColumn profile .eight bounds c

def CheckedColumns (first count : ℕ) : Prop := ∀ c : Fin count, check (first+c.val) = true

theorem joinColumns {first left right : ℕ}
    (before : CheckedColumns first left) (after : CheckedColumns (first+left) right) :
    CheckedColumns first (left+right) := by
  intro c
  by_cases small : c.val < left
  · exact before ⟨c.val, small⟩
  have c_lt := c.isLt
  have out := after ⟨c.val-left, by omega⟩
  change check ((first+left)+(c.val-left)) = true at out
  change check (first+c.val) = true
  rwa [show first+c.val = (first+left)+(c.val-left) by omega]

private theorem atZero {P : ℕ → Prop} {limit c : ℕ}
    (checked : ∀ i : Fin limit, P (0+i.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (checked ⟨c, valid⟩)

attribute [local irreducible] check checkColumn

theorem from_columns {i : Fin 6} {limit : ℕ} (passed : CheckedColumns 0 limit)
    (length : packetCount (profile.row i) ≤ limit)
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (margin : PacketMargin (profile.row i) (MixedPhysical.cost (profile.row i) .eight (bounds i)))
    {n : ℕ} (score : InFiniteScore (profile.row i).lo (profile.row i).hi n) : HoldsAt n := by
  apply MixedFamily.row_of_columns theta root i _ margin score
  intro c hc
  have bound := atZero (P:=fun k => check k = true) passed (hc.trans_le length)
  unfold check at bound
  exact bound

end OppermannP2.HalfGreaves.MixedFamily.Family128
