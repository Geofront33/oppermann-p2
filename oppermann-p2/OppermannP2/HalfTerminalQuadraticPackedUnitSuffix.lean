import OppermannP2.HalfTerminalQuadraticPackedUnitPrograms
import OppermannP2.HalfTerminalQuadraticPackedSuffix

/-! Restrict a packed physical candidate to the addresses at or above a cutoff. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitPrograms

open LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get unitValue)
open PackedUnitTruncation.Stage1601 (count)

set_option Elab.async false
noncomputable section

/-- Coordinate requests use the coordinate instruction. Literal register reads
of 20 would instead ask for the absolute coordinate tape directly. -/
def RelativeCoordinate : Expr → Prop
  | .num _ | .coord => True
  | .get c _ => c ≠ 20
  | .add a b | .sub a b | .least a b | .left _ a b =>
    RelativeCoordinate a ∧ RelativeCoordinate b
  | .term _ _ a => RelativeCoordinate a
  | .hard a p n _ => RelativeCoordinate a ∧ p ≠ 20 ∧ n ≠ 20

instance (e : Expr) : Decidable (RelativeCoordinate e) := by
  induction e <;> unfold RelativeCoordinate <;> infer_instance

private theorem unitValue_agreement {first second : ℕ→ℕ→ℕ} {offset s laneCount : ℕ}
    (agrees : ∀ c t,c ≠ 20 → offset ≤ t → first c t=second c t)
    (live : offset ≤ s) (e : Expr) (relative : RelativeCoordinate e) :
    unitValue first laneCount s e=unitValue second laneCount s e := by
  induction e with
  | num | coord => rfl
  | get c shift =>
    simp only [unitValue, agrees c (s+shift) relative (by omega)]
  | add a b ha hb => simp only [unitValue,ha relative.1,hb relative.2]
  | sub a b ha hb => simp only [unitValue,ha relative.1,hb relative.2]
  | least a b ha hb => simp only [unitValue,ha relative.1,hb relative.2]
  | term low high a h => simp only [unitValue,h relative]
  | hard a p n shift h =>
    simp only [unitValue, h relative.1, agrees p (s+shift) relative.2.1 (by omega),
      agrees n (s+shift) relative.2.2 (by omega)]
  | left cut a b ha hb => simp only [unitValue,ha relative.1,hb relative.2]

def suffixRegs (regs : ℕ → ℕ) (offset column : ℕ) : ℕ :=
  if column=20 then coords else drop (regs column) offset

def evaluateSuffix (regs : ℕ → ℕ) (offset : ℕ) (e : Expr) : Option ℕ :=
  PackedCache.evaluateShared (count-offset) (Simd.Cache.make (count-offset)) (suffixRegs regs offset)
    (suffixExpr offset e)

theorem evaluateSuffix_view {regs : ℕ → ℕ} {offset s out : ℕ} {e : Expr}
    (first : offset ≤ s) (live : s < count) (relative : RelativeCoordinate e)
    (checked : evaluateSuffix regs offset e=some out) :
    view out (s-offset)=unitValue (fun c i=>digit (regs c) i) count s e := by
  have fit : s-offset < count-offset := by omega
  have localFit : s-offset < 34176 := Nat.lt_of_lt_of_le fit (Nat.sub_le _ _)
  have coordsHere : view (suffixRegs regs offset 20) (s-offset)=((s-offset:ℕ):ℤ) := by
    change view coords (s-offset)=((s-offset:ℕ):ℤ)
    exact coords_get localFit
  unfold evaluateSuffix at checked
  rw [PackedCache.evaluateShared_eq] at checked
  have result := fastShared_suffix_get (Nat.sub_le _ _) fit coordsHere checked
  rw [Nat.add_sub_of_le (first.trans live.le),Nat.add_sub_of_le first] at result
  apply result.trans
  refine unitValue_agreement ?_ first e relative
  intro c t aside line
  simp only [suffixRegs,ite_eq_right aside,digit_drop,Nat.add_sub_of_le line]

def Context.evaluateSuffix (source : Context) := PackedUnitPrograms.evaluateSuffix source.regs

theorem Context.evalSuffix_view {source : Context} {offset s out : ℕ} {e : Expr}
    (first : offset ≤ s) (live : s < count) (relative : RelativeCoordinate e)
    (checked : source.evaluateSuffix offset e=some out) :
    view out (s-offset)=unitValue (fun c i=>digit (source.regs c) i) count s e :=
  evaluateSuffix_view first live relative checked

#print axioms Context.evalSuffix_view

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitPrograms
