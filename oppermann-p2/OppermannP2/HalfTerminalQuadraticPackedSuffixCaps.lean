import OppermannP2.HalfTerminalQuadraticPackedSuffixPhysical

/-! A proposed checkpoint may replace a sound state when every retained bound increases. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2
open LegendreP2.FiniteSieve.SimdWords (digit guardedMin)
open LegendreP2.Joint.Packed (view minimum_get)

set_option Elab.async false

def packedWordsLE (count smaller larger : ℕ) : Bool :=
  guardedMin count smaller larger == some smaller

theorem packedWordsLE_view {count smaller larger i : ℕ} (live : i < count)
    (checked : packedWordsLE count smaller larger=true) : view smaller i ≤ view larger i := by
  have equality : guardedMin count smaller larger=some smaller := beq_iff_eq.mp checked
  have digit := minimum_get equality live
  omega

theorem packedWordsLE_digit {count smaller larger i : ℕ} (live : i < count)
    (checked : packedWordsLE count smaller larger=true) : digit smaller i ≤ digit larger i := by
  have result := packedWordsLE_view live checked
  unfold view at result
  omega

def PackedStage.checkCovers (count : ℕ) (trusted proposed : PackedStage) : Bool :=
  packedWordsLE count trusted.hard.a proposed.hard.a &&
  packedWordsLE count proposed.hard.b trusted.hard.b &&
  (List.range 4).all (fun m => packedWordsLE count (trusted.word m true) (proposed.word m true) &&
    packedWordsLE count (trusted.word m false) (proposed.word m false))

theorem PackedStage.checkCovers_sound {offset half Q n A lower level cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {trusted proposed : PackedStage} {baseWords : FiniteSieve.Table}
    (top : terminalHigh=2*(offset+half)+1)
    (prior : (trusted.fillFrom baseWords offset cap).Sound Q n A lower level initial base P w)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ cap)
    (baseBound : ∀ {d s}, TerminalCell lower base d s → HalfJoint.hardMass Q n A d base ≤ baseWords.pos s)
    (checked : trusted.checkCovers (half+1) proposed=true) :
    (proposed.fillFrom baseWords offset cap).Sound Q n A lower level initial base P w := by
  obtain ⟨positive,negative,marked⟩ :=
    (show packedWordsLE (half+1) trusted.hard.a proposed.hard.a=true ∧
        packedWordsLE (half+1) proposed.hard.b trusted.hard.b=true ∧
        (List.range 4).all (fun m =>
          packedWordsLE (half+1) (trusted.word m true) (proposed.word m true) &&
          packedWordsLE (half+1) (trusted.word m false) (proposed.word m false))=true from by
      simpa only [checkCovers,Bool.and_eq_true,and_assoc] using checked)
  refine prior.transfer_selected ?_ weights baseBound
  intro s live keep
  obtain ⟨first,lane,rfl⟩ := keep
  have fits : lane-offset < half+1 := by omega
  have keep : 2*offset ≤ 2*lane ∧ 2 ∣ 2*lane := ⟨first,⟨lane,rfl⟩⟩
  have index : (2*lane-2*offset)/2=lane-offset := by omega
  have upper := packedWordsLE_digit fits positive
  have lower := packedWordsLE_digit fits negative
  have signedUp : (digit trusted.hard.a (lane-offset):ℤ) ≤ digit proposed.hard.a (lane-offset) := by
    exact_mod_cast upper
  have signedDown : -(digit trusted.hard.b (lane-offset):ℤ) ≤ -(digit proposed.hard.b (lane-offset):ℤ) := by
    exact neg_le_neg (by exact_mod_cast lower)
  simp only [CoversAt,fillFrom,selectedFill,ite_eq_left keep,readFrom,read,index]
  refine ⟨signedUp,signedDown,?_⟩
  intro m _
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp marked m.val (List.mem_range.mpr m.isLt))
  exact ⟨packedWordsLE_view fits row.1,packedWordsLE_view fits row.2⟩

#print axioms PackedStage.checkCovers_sound

end OppermannP2.HalfTerminalQuadratic
