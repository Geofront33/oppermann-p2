import OppermannP2.HalfTerminalQuadraticPackedCache

/-! Packed evaluation only reads the registers named by its expression. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedCache

open LegendreP2.FiniteSieve.Simd
open LegendreP2.FiniteSieve.SimdWords (drop)
open LegendreP2.Joint.Packed (Expr)
open LegendreP2.Joint.Terminal.Machine (competing)
open private competing_spec from LegendreP2.JointTerminalSharedExpr

set_option Elab.async false

def registers : Expr → List ℕ
  | .num _ => []
  | .coord => [20]
  | .get column _ => [column]
  | .add left right | .sub left right | .least left right | .left _ left right =>
    registers left ++ registers right
  | .term _ _ child => registers child
  | .hard child positive negative _ => positive::negative::registers child

def InputsAgree (a b : ℕ → ℕ) (e : Expr) : Prop :=
  ∀ i∈registers e, a i=b i

private theorem read_agreement (a b : ℕ → ℕ) (lanes column shift : ℕ) (masks : Cache.Masks)
    (fast : Bool) (same : a column=b column) :
    evaluate lanes masks a fast (.get column shift)=evaluate lanes masks b fast (.get column shift) := by
  change some (Cache.blend (lanes-shift) (drop (a column) shift) masks.signedBias)=
    some (Cache.blend (lanes-shift) (drop (b column) shift) masks.signedBias)
  rw [same]

theorem evaluate_congr {a b : ℕ → ℕ} {e : Expr} (same : InputsAgree a b e)
    (lanes : ℕ) (masks : Cache.Masks) (fast : Bool) :
    evaluate lanes masks a fast e=evaluate lanes masks b fast e := by
  induction e generalizing fast with
  | num => rfl
  | coord => exact read_agreement a b lanes 20 0 masks fast (same 20 (by simp [registers]))
  | get column shift => exact read_agreement a b lanes column shift masks fast (same column (by simp [registers]))
  | term _ _ _ ih => simp only [evaluate,ih same]
  | add l r ihL ihR | sub l r ihL ihR | least l r ihL ihR | left _ l r ihL ihR =>
    have left : InputsAgree a b l := fun i hi => same i (List.mem_append_left _ hi)
    have right : InputsAgree a b r := fun i hi => same i (List.mem_append_right _ hi)
    simp only [evaluate,ihL left,ihR right]
  | hard child pos neg _ ih =>
    have p : a pos=b pos := same pos (by simp [registers])
    have n : a neg=b neg := same neg (by simp [registers])
    have inside : InputsAgree a b child := fun i hi => same i (by simp [registers,hi])
    cases fast with
    | false => simp only [evaluate,p,n,ih inside]
    | true =>
      cases child <;> have reduced := ih inside false <;>
        simp only [evaluate] at reduced ⊢ <;> rw [p,n] <;>
        first | rfl | rw [reduced]

theorem evaluateShared_congr {a b : ℕ → ℕ} {e : Expr} (same : InputsAgree a b e)
    (lanes : ℕ) (masks : Cache.Masks) :
    evaluateShared lanes masks a e=evaluateShared lanes masks b e := by
  induction e <;> try exact evaluate_congr same lanes masks true
  rename_i cut l r ihL ihR
  have left : InputsAgree a b l := fun i hi => same i (List.mem_append_left _ hi)
  have right : InputsAgree a b r := fun i hi => same i (List.mem_append_right _ hi)
  cases first : competing l r with
  | some other =>
    have inside : InputsAgree a b other := by
      intro i hi
      apply left
      rw [competing_spec first]
      exact List.mem_append_right _ hi
    simp only [evaluateShared,first,ihR right,evaluate_congr inside]
  | none =>
    cases second : competing r l with
    | some other =>
      have inside : InputsAgree a b other := by
        intro i hi
        apply right
        rw [competing_spec second]
        exact List.mem_append_right _ hi
      simp only [evaluateShared,first,second,ihL left,evaluate_congr inside]
    | none => simp only [evaluateShared,first,second,ihL left,ihR right]

#print axioms evaluateShared_congr

end OppermannP2.HalfTerminalQuadratic.PackedCache
