module

public import LegendreP2.JointTerminalSharedExpr
public import LegendreP2.JointTerminalCachedMasks

@[expose] public section

namespace LegendreP2.Joint.Terminal.Machine
open FiniteSieve SimdWords
open LegendreP2.Joint.Packed (Expr)
open Simd.Cache
set_option maxRecDepth 80000
set_option maxHeartbeats 600000

def evalWith (s : Masks) (r : ℕ→ℕ) : Expr→Option ℕ
  | .add a b => do s.signedAdd (←evalWith s r a) (←evalWith s r b)
  | .sub a b => do s.offset (←evalWith s r a) (←evalWith s r b)
  | .least a b => do s.minimum (←evalWith s r a) (←evalWith s r b)
  | .term l h a => do s.scale l h (←evalWith s r a)
  | .left k a b => do return blend k (←evalWith s r a) (←evalWith s r b)
  | .get c d => some (blend (34176-d) (drop (r c) d) s.signedBias)
  | e => fastEval 34176 r e

private theorem evalWith_eq (r : ℕ→ℕ) (e : Expr) : evalWith (make 34176) r e=fastEval 34176 r e := by
  induction e with
  | num v=>rfl
  | coord=>rfl
  | hard a p n d _=>rfl
  | get c d=>rw [evalWith,blend_eq];rfl
  | _=>simp only [evalWith,fastEval,signedAdd_eq,offset_eq,minimum_eq,scale_eq,Packed.leanScale_eq,min158_eq,blend_eq, *]

def cachedExpr (s : Masks) (r : ℕ→ℕ) : Expr→Option ℕ
  | .left cut left right => do
    if let some other:=competing left right then
      let old←cachedExpr s r right
      let new←evalWith s r other
      let best←s.minimum old new
      return blend cut best old
    if let some other:=competing right left then
      let old←cachedExpr s r left
      let new←evalWith s r other
      let best←s.minimum old new
      return blend cut old best
    return blend cut (←cachedExpr s r left) (←cachedExpr s r right)
  | e => evalWith s r e

theorem cachedExpr_eq (r : ℕ→ℕ) (e : Expr) : cachedExpr (make 34176) r e=fastShared 34176 r e := by
  induction e with
  | left c a b ha hb=>
    simp only [cachedExpr,fastShared,evalWith_eq,minimum_eq,min158_eq,blend_eq,ha,hb]
    rfl
  | _=>exact evalWith_eq r _

/-- The prefix expression uses the ordinary (non-shared) evaluator. -/
def cachedPlain (s : Masks) (r : ℕ→ℕ) (e : Expr) := evalWith s r e

theorem cachedPlain_eq (r : ℕ→ℕ) (e : Expr) : cachedPlain (make 34176) r e=fastEval 34176 r e :=
  evalWith_eq r e

end LegendreP2.Joint.Terminal.Machine
