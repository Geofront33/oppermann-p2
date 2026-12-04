import LegendreP2.JointSignedWords
import LegendreP2.SimdCachedOps

/-! Assembly of a packed offer from directed candidates and interval endpoints. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitRoutes

open LegendreP2.FiniteSieve SimdWords
open LegendreP2.Joint.Packed (view)

/-- A route takes the first candidate whose exclusive endpoint exceeds the address. -/
def assembleRuns (last : ℕ) : List (ℕ×ℕ) → ℕ
  | [] => last
  | (stop,word)::rest => Simd.Cache.blend stop word (assembleRuns last rest)

def selected (s last : ℕ) : List (ℕ×ℕ) → ℕ
  | [] => last
  | (stop,word)::rest => if s<stop then word else selected s last rest

theorem assembleRuns_view (s last : ℕ) (pieces : List (ℕ×ℕ)) :
    view (assembleRuns last pieces) s=view (selected s last pieces) s := by
  induction pieces with
  | nil => rfl
  | cons head tail previous =>
    obtain ⟨cut,word⟩ := head
    simp only [assembleRuns,Simd.Cache.blend_eq,selected,view,mix_get]
    split <;> first | rfl | exact previous

theorem assembleRuns_cons_view (s last stop word : ℕ) (pieces : List (ℕ×ℕ)) :
    view (assembleRuns last ((stop,word)::pieces)) s=
      if s<stop then view word s else view (assembleRuns last pieces) s := by
  simp only [assembleRuns,Simd.Cache.blend_eq,view,mix_get]
  split <;> rfl

#print axioms assembleRuns_view

end OppermannP2.HalfTerminalQuadratic.PackedUnitRoutes
