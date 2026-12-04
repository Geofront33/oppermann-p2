import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.MarkerChord
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.PhysicalGross
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.PhysicalTail
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.RefundVerified
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.AffineRefund
import OppermannP2.Analytic.AdaptiveD9BandQuadraticMargin

/-! The shared gross slope and the two affine charges give an exact
quadratic on the interior of each parity axis. A single interior
endpoint per parity suffices for the margin test. -/

namespace OppermannP2.AdaptiveD9SharedMark2335Through2347

open AdaptiveD9BandAxes
open AdaptiveD9BandQuadraticMargin (margin lower_from_left lower_from_right)

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def readIndex (k : Fin 12) : Fin 29 := AdaptiveD9BandAxes.translate 10 (by decide) k

private def net (k : Fin 12) : ℝ :=
  physicalGrossLower k-physicalMarkUpper k+AdaptiveD9CompactBand2325Through2354.physicalPairAffineLower (readIndex k)-
  (trim k:ℝ)*1-localMarkChord k+AdaptiveD9CompactBand2325Through2354.commonRefundChord (readIndex k)-(489798128:ℝ)*trim k

private def address (p : Fin 2) (j : ℕ) (upper : j ≤ 5) : Fin 12 :=
  ⟨p.val+2*j, by have fit := p.isLt; omega⟩

private def evenNet := margin 177456252 (3160312645091/5) (-67223492648)
private def oddNet := margin 176527911 (-26373028866252/65) (41431501388196/13)

private theorem interior (p : Fin 2) {j : ℕ} (left : 1≤j) (right : j≤4) :
    net (address p j (by omega)) = if p.val=0 then evenNet j else oddNet j := by
  have pfit := p.isLt
  let k := address p j (by omega)
  have value : k.val=p.val+2*j := rfl
  have phaseK : phase k=p := by apply Fin.ext; dsimp [phase]; rw [value]; omega
  have ordinalK : (ordinal k).val=j := by dsimp [ordinal]; rw [value]; omega
  have wideVal : (readIndex k).val=10+p.val+2*j := by change 10+k.val=_; rw [value]; omega
  have phaseWide : phase (readIndex k)=p := by apply Fin.ext; dsimp [phase]; rw [wideVal]; omega
  have ordinalWide : (ordinal (readIndex k)).val=5+j := by dsimp [ordinal]; rw [wideVal]; omega
  have wideDiv : (readIndex k).val/2=5+j := ordinalWide
  have away : ¬(k.val<2 ∨ 10≤k.val) := by rw [value]; omega
  have first : k.val≠(firstPhysicalHeight p).val := by
    change _ ≠ p.val+2*0
    rw [value]
    omega
  have last : k.val≠(lastPhysicalHeight p).val := by
    change _ ≠ p.val+2*((12+1-p.val)/2-1)
    rw [value]
    omega
  have globalFirst : readIndex k≠AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight p := by
    intro eq
    have step := congrArg Fin.val eq
    change _ = p.val+2*0 at step
    rw [wideVal] at step
    omega
  have y : trim k=1139+j := by unfold trim; rw [value]; omega
  have height : localHeight k=2335+p.val+2*j := by unfold localHeight; rw [value]; omega
  have totalHeight : AdaptiveD9CompactBand2325Through2354.localHeight (readIndex k)=2335+p.val+2*j := by
    unfold AdaptiveD9CompactBand2325Through2354.localHeight
    rw [wideVal]
    omega
  have totalTrim : AdaptiveD9CompactBand2325Through2354.trim (readIndex k)=1139+j := by unfold AdaptiveD9CompactBand2325Through2354.trim; rw [wideVal]; omega
  have gross : 3*trim k-(localHeight k+1)=1081-p.val+j := by rw [y,height]; omega
  have steps : AdaptiveD9CompactBand2325Through2354.localHeight (readIndex k)+1-AdaptiveD9CompactBand2325Through2354.trim (readIndex k)-
      (AdaptiveD9CompactBand2325Through2354.localHeight (AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight p)+1-AdaptiveD9CompactBand2325Through2354.trim (AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight p))=5+j := by
    rw [totalHeight,totalTrim]
    change 2335+p.val+2*j+1-(1139+j) - (2325+(p.val+2*0)+1-(1134+(p.val+2*0)/2)) = 5+j
    omega
  have modk : k.val%2=p.val := by rw [value]; omega
  have divk : k.val/2=j := by rw [value]; omega
  have tailStep : trim k-1139=j := by rw [y]; omega
  change net k = _
  simp only [net,physicalGrossLower,ite_eq_right away,physicalMarkUpper,phaseK,ite_eq_right first,ite_eq_right last,
    AdaptiveD9CompactBand2325Through2354.physicalPairAffineLower,phaseWide,ite_eq_right globalFirst,steps,growingGrossLower,gross,modk,divk,
    physicalMarkEnvelope,tailStep,height,y,localMarkChord,AdaptiveD9CompactBand2325Through2354.commonRefundChord,bandChord,chord,
    phaseK,phaseWide,ordinalK,ordinalWide]
  fin_cases p
  all_goals
    norm_num [AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight,AdaptiveD9CompactBand2325Through2354.trim,AdaptiveD9CompactBand2325Through2354.affineRefundReceipt,AdaptiveD9CompactBand2325Through2354.firstRefund,AdaptiveD9CompactBand2325Through2354.lastRefund,
      markLeft,markRight,firstMarked,lastMarked,trim,liftParity,terminalOrdinal,
      AdaptiveD9BandAxes.first,AdaptiveD9BandAxes.last,axisLength,lift,evenNet,oddNet,margin]
    <;> (try simp only [show ¬ (2335+0+2*j)%2 = 0 by omega, show (2335+1+2*j)%2 = 0 by omega, ite_eq_left,ite_eq_right])
    <;> rw [phaseK,phaseWide,wideDiv]
    <;> norm_num
    <;> (first | rw [show 3*(1139+j)-(2335+2*j+1)=1081+j by omega] | rw [show 3*(1139+j)-(2336+2*j+1)=1080+j by omega])
    <;> push_cast
    <;> ring

private theorem edges :
    (0≤net ⟨0,by decide⟩) ∧ (0≤net ⟨1,by decide⟩) ∧ (0≤net ⟨10,by decide⟩) ∧ (0≤net ⟨11,by decide⟩) := by
  have first_eq (q : Fin 29) : q=AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight (phase q) ↔ q.val<2 := by
    have position : (AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight (phase q)).val=q.val%2 := rfl
    rw [Fin.ext_iff,position]
    omega
  simp only [net,AdaptiveD9CompactBand2325Through2354.physicalPairAffineLower,first_eq]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [net,physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
          physicalMarkEnvelope,localMarkChord,markLeft,markRight,firstMarked,lastMarked,
          AdaptiveD9CompactBand2325Through2354.physicalPairAffineLower,
          AdaptiveD9CompactBand2325Through2354.affineRefundReceipt,
          AdaptiveD9CompactBand2325Through2354.commonRefundChord,
          AdaptiveD9CompactBand2325Through2354.firstRefund,AdaptiveD9CompactBand2325Through2354.lastRefund,
          AdaptiveD9CompactBand2325Through2354.firstPhysicalHeight,AdaptiveD9CompactBand2325Through2354.trim,
          AdaptiveD9CompactBand2325Through2354.localHeight,bandChord,chord,phase,ordinal,
          axisLength,AdaptiveD9BandAxes.translate,first,last,lift,readIndex,liftParity,terminalOrdinal,
          firstPhysicalHeight,lastPhysicalHeight,firstMarkPrice,lastMarkPrice,localHeight,trim]

theorem margin_floor_quadratic (k : Fin 12) :
    (489798128:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      AdaptiveD9CompactBand2325Through2354.physicalPairAffineLower (AdaptiveD9BandAxes.translate 10 (by decide) k)-(trim k:ℝ)*1-
      localMarkChord k+AdaptiveD9CompactBand2325Through2354.commonRefundChord (AdaptiveD9BandAxes.translate 10 (by decide) k) := by
  have positive : 0≤net k := by
    by_cases border : k.val<2 ∨ 10≤k.val
    · have variants : k.val=0 ∨ k.val=1 ∨ k.val=10 ∨ k.val=11 := by
        have fit := k.isLt
        omega
      have reduced : k=⟨0,by decide⟩ ∨ k=⟨1,by decide⟩ ∨ k=⟨10,by decide⟩ ∨ k=⟨11,by decide⟩ := by
        simpa only [Fin.ext_iff] using variants
      rcases reduced with h|h|h|h
      · exact h.symm ▸ edges.1
      · exact h.symm ▸ edges.2.1
      · exact h.symm ▸ edges.2.2.1
      · exact h.symm ▸ edges.2.2.2
    · let p := phase k
      let j := k.val/2
      have low : 1≤j := by unfold j; omega
      have upper : j≤4 := by unfold j; omega
      have matchAddress : address p j (by omega) = k := by
        apply Fin.ext
        dsimp [address,p,j,phase]
        omega
      have fit := interior p low upper
      rw [matchAddress] at fit
      rw [fit]
      by_cases even : p.val=0
      · rw [ite_eq_left even]
        apply (show (0:ℝ)≤evenNet 1 by norm_num [evenNet,margin]).trans
        exact lower_from_left (by norm_num) (by exact_mod_cast low) (by norm_num)
      · rw [ite_eq_right even]
        apply (show (0:ℝ)≤oddNet 4 by norm_num [oddNet,margin]).trans
        exact lower_from_right (by norm_num) (by exact_mod_cast upper) (by norm_num)
  exact sub_nonneg.mp positive

#print axioms margin_floor_quadratic

end
end OppermannP2.AdaptiveD9SharedMark2335Through2347
