import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedTotals
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkedRounding

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

open AdaptiveD9BandAxes

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

attribute [local irreducible] analyticMarkedFor markedModel markedSlack

def firstMarked (p : Fin 2) : ℕ := if p.val=0 then 8303614340644 else 8293797284286
def lastMarked (p : Fin 2) : ℕ := if p.val=0 then 8290060413867 else 8286720556856

def markLeft (p : Fin 2) : ℝ := (1118:ℝ)*firstMarked p
def markRight (p : Fin 2) : ℝ := (trim (liftParity p (terminalOrdinal p)):ℝ)*lastMarked p

def localMarkChord (k : Fin 16) : ℝ := bandChord (by decide) markLeft markRight k

theorem localMarkChord_sound (k : Fin 16) :
    (trim k:ℝ)*analyticMarkedFor packedPower k ≤ localMarkChord k+(trim k:ℝ)*50587024 := by
  have first_bound (p : Fin 2) : markedModel p 0 ≤ markLeft p := by
    have bound := (markedModel_between p (firstOrdinal p)).1
    rw [show (firstOrdinal p).val=0 from rfl,Nat.cast_zero,mul_zero] at bound
    fin_cases p
    · change _ ≤ (trim ⟨0,by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨0,by decide⟩:ℝ) at bound
      rw [endpoint0] at bound
      simpa [markLeft,firstMarked,trim] using bound
    · change _ ≤ (trim ⟨1,by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨1,by decide⟩:ℝ) at bound
      rw [endpoint1] at bound
      simpa [markLeft,firstMarked,trim] using bound
  have last_bound (p : Fin 2) : markedModel p (2*(terminalOrdinal p).val) ≤ markRight p := by
    have bound := (markedModel_between p (terminalOrdinal p)).1
    fin_cases p
    · change _ ≤ (trim ⟨14,by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨14,by decide⟩:ℝ) at bound
      rw [endpoint14] at bound
      simpa [markRight,lastMarked,liftParity,terminalOrdinal,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.last,
        AdaptiveD9BandAxes.axisLength] using bound
    · change _ ≤ (trim ⟨15,by decide⟩:ℝ)*(analyticMarkedFor packedPower ⟨15,by decide⟩:ℝ) at bound
      rw [endpoint15] at bound
      simpa [markRight,lastMarked,liftParity,terminalOrdinal,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.last,
        AdaptiveD9BandAxes.axisLength] using bound
  have chord := convex_le_chord (by decide : 4 ≤ 16) markedModel markLeft markRight
    markedModel_convex first_bound last_bound (phase k) (ordinal k)
  have mark := (markedModel_between (phase k) (ordinal k)).2
  have fit : (1048:ℝ)≤trim k := by
    exact_mod_cast (show 1048 ≤ trim k from (by decide : 1048≤1118).trans (Nat.le_add_right ..))
  have slack := markedSlack_bound fit
  unfold localMarkChord bandChord
  simp only [liftParity,lift_ordinal] at mark
  linarith only [chord,mark,slack]

#print axioms localMarkChord_sound

end
end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
