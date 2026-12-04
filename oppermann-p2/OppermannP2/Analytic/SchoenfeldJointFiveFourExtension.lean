import OppermannP2.Analytic.SchoenfeldJointFiveExtension
import OppermannP2.HalfTerminalFiveSharedMiddleRowClaims
import FiveArchiveThrough2428

/-! Four consecutive terminal rows use one observation trace and two shared
Abel budgets. Their interval overlaps the previously verified initial range. -/

namespace OppermannP2.HalfJoint

open HalfTerminalFive

set_option Elab.async false
set_option exponentiation.threshold 35000

private theorem band_large {n lo hi : ℕ} (above : 26608≤lo)
    (band : InFiniteScore lo hi n) : 2^60≤n := by
  by_contra! small
  have limited := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at limited
  have first : 60*128<lo := (by decide : 60*128<26608).trans_le above
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) first)) (band.1.trans limited)

theorem five_middle_through26672 {n : ℕ} (band : InFiniteScore 26608 26672 n) : HoldsAt n := by
  by_cases early : (n+1)^128≤2^26624
  · have inside : InFiniteScore 26608 26624 n := ⟨band.1,early⟩
    exact SharedMiddlePilot.row39 inside (fun _ _ =>
      FiveArchiveThrough2428.observed (band_large le_rfl inside) (by decide) inside)
  by_cases second : (n+1)^128≤2^26640
  · have inside : InFiniteScore 26624 26640 n := ⟨(lt_of_not_ge early).le,second⟩
    exact SharedMiddlePilot.row40 inside (fun _ _ =>
      FiveArchiveThrough2428.observed (band_large (by decide) inside) (by decide) inside)
  by_cases third : (n+1)^128≤2^26656
  · have inside : InFiniteScore 26640 26656 n := ⟨(lt_of_not_ge second).le,third⟩
    exact SharedMiddlePilot.row41 inside (fun _ _ =>
      FiveArchiveThrough2428.observed (band_large (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26656 26672 n := ⟨(lt_of_not_ge third).le,band.2⟩
  exact SharedMiddlePilot.row42 inside (fun _ _ =>
    FiveArchiveThrough2428.observed (band_large (by decide) inside) (by decide) inside)

theorem initial_through26672 {n : ℕ} (start : 2≤n)
    (past : (n+1)^128≤2^26672) : HoldsAt n := by
  by_cases early : (n+1)^128≤2^26608
  · exact initial_through26608 start early
  exact five_middle_through26672 ⟨(lt_of_not_ge early).le,past⟩

#print axioms five_middle_through26672
#print axioms initial_through26672

end OppermannP2.HalfJoint
