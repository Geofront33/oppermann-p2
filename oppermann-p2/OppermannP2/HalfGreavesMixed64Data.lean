import OppermannP2.HalfGreavesMixedFamily
import OppermannP2.HalfGreavesMixedRow44Data
import OppermannP2.HalfGreavesMixedRow45Data
import OppermannP2.HalfGreavesMixedRow46Data
import OppermannP2.HalfGreavesMixedRow47Data
import OppermannP2.HalfGreavesMixedRow48Data
import OppermannP2.HalfGreavesMixedRow49Data
import OppermannP2.HalfGreavesMixedRow50Data
import OppermannP2.HalfGreavesMixedRow51Data

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open FullExact (Row Valid edgeAt PacketMargin packetCount)
open Reduced (Z)

private def rowAt (i : Fin 8) : Row :=
  let lo := 12544+64*i.val
  ⟨lo,lo+64,12,40⟩

private theorem row_valid (i : Fin 8) : Valid (rowAt i) := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rowAt, edgeAt, Z] <;> omega

private def extraAt (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | _ => 4

def profile : Profile 8 where
  row := rowAt
  extra := extraAt
  span := 64
  valid := row_valid
  bits := fun _ => rfl
  span_eq := by intro i; simp [rowAt]
  extra_le := by decide +kernel

def bounds : SubpacketBound.Bounds 8 := fun i =>
  match i.val with
  | 0 => MixedRow44.bounds
  | 1 => MixedRow45.bounds
  | 2 => MixedRow46.bounds
  | 3 => MixedRow47.bounds
  | 4 => MixedRow48.bounds
  | 5 => MixedRow49.bounds
  | 6 => MixedRow50.bounds
  | _ => MixedRow51.bounds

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

theorem from_columns {i : Fin 8} {limit : ℕ} (passed : CheckedColumns 0 limit)
    (length : packetCount (profile.row i) ≤ limit)
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (margin : PacketMargin (profile.row i) (MixedPhysical.cost (profile.row i) .eight (bounds i)))
    {n : ℕ} (score : InFiniteScore (profile.row i).lo (profile.row i).hi n) : HoldsAt n := by
  apply MixedFamily.row_of_columns theta root i _ margin score
  intro c hc
  have bound := atZero (P:=fun k => check k = true) passed (hc.trans_le length)
  unfold check at bound
  exact bound

end OppermannP2.HalfGreaves.MixedFamily.Family64
