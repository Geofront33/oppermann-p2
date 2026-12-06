import OppermannP2.Analytic.D9H1144MixedPrefix
import OppermannP2.Analytic.D9H1144TerminalQuotes

/-! A single spatial certificate covers both bands from height 1144 to 1156. -/

namespace OppermannP2.D9Terminal.H1144

open Finset Real BrunBudget D9CoarseProfile
open BrunMarkedAdapter (sieveSign)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.unitWeight from OppermannP2.Analytic.D9TerminalSpatial

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def mixedSpatial (i : ℕ) : ℕ :=
  productWord (markWord anchor i) (productWord (normalizationWord anchor)
    (productWord (heightWord 1) (prefixCost i)+terminalCost i))

private def costGroup (start count : ℕ) : ℕ := ((List.range' start count).map mixedSpatial).sum

private theorem addGroup {stop count paid next : ℕ} (range : 115 ≤ stop)
    (previous : (∑ i ∈ Ico 115 stop, mixedSpatial i) = paid)
    (group : costGroup stop count = next) :
    (∑ i ∈ Ico 115 (stop+count), mixedSpatial i) = paid+next := by
  rw [←sum_Ico_consecutive mixedSpatial range (Nat.le_add_right _ _),previous]
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←costGroup,group]

private theorem cost0 : costGroup 115 16 = 569856769 := by decide +kernel
private theorem costThrough0 : (∑ i ∈ Ico 115 131, mixedSpatial i) = 569856769 := @addGroup 115 16 0 569856769 (by decide) (by simp) cost0
private theorem cost1 : costGroup 131 16 = 530870618 := by decide +kernel
private theorem costThrough1 : (∑ i ∈ Ico 115 147, mixedSpatial i) = 1100727387 := @addGroup 131 16 569856769 530870618 (by decide) costThrough0 cost1
private theorem cost2 : costGroup 147 16 = 483706125 := by decide +kernel
private theorem costThrough2 : (∑ i ∈ Ico 115 163, mixedSpatial i) = 1584433512 := @addGroup 147 16 1100727387 483706125 (by decide) costThrough1 cost2
private theorem cost3 : costGroup 163 16 = 496200219 := by decide +kernel
private theorem costThrough3 : (∑ i ∈ Ico 115 179, mixedSpatial i) = 2080633731 := @addGroup 163 16 1584433512 496200219 (by decide) costThrough2 cost3
private theorem cost4 : costGroup 179 16 = 1046273726 := by decide +kernel
private theorem costThrough4 : (∑ i ∈ Ico 115 195, mixedSpatial i) = 3126907457 := @addGroup 179 16 2080633731 1046273726 (by decide) costThrough3 cost4
private theorem cost5 : costGroup 195 16 = 1688240349 := by decide +kernel
private theorem costThrough5 : (∑ i ∈ Ico 115 211, mixedSpatial i) = 4815147806 := @addGroup 195 16 3126907457 1688240349 (by decide) costThrough4 cost5
private theorem cost6 : costGroup 211 16 = 2072047329 := by decide +kernel
private theorem costThrough6 : (∑ i ∈ Ico 115 227, mixedSpatial i) = 6887195135 := @addGroup 211 16 4815147806 2072047329 (by decide) costThrough5 cost6
private theorem cost7 : costGroup 227 16 = 2285705849 := by decide +kernel
private theorem costThrough7 : (∑ i ∈ Ico 115 243, mixedSpatial i) = 9172900984 := @addGroup 227 16 6887195135 2285705849 (by decide) costThrough6 cost7
private theorem cost8 : costGroup 243 16 = 2975087834 := by decide +kernel
private theorem costThrough8 : (∑ i ∈ Ico 115 259, mixedSpatial i) = 12147988818 := @addGroup 243 16 9172900984 2975087834 (by decide) costThrough7 cost8
private theorem cost9 : costGroup 259 16 = 3883127829 := by decide +kernel
private theorem costThrough9 : (∑ i ∈ Ico 115 275, mixedSpatial i) = 16031116647 := @addGroup 259 16 12147988818 3883127829 (by decide) costThrough8 cost9
private theorem cost10 : costGroup 275 16 = 4073166841 := by decide +kernel
private theorem costThrough10 : (∑ i ∈ Ico 115 291, mixedSpatial i) = 20104283488 := @addGroup 275 16 16031116647 4073166841 (by decide) costThrough9 cost10
private theorem cost11 : costGroup 291 16 = 4217459476 := by decide +kernel
private theorem costThrough11 : (∑ i ∈ Ico 115 307, mixedSpatial i) = 24321742964 := @addGroup 291 16 20104283488 4217459476 (by decide) costThrough10 cost11
private theorem cost12 : costGroup 307 16 = 3656425498 := by decide +kernel
private theorem costThrough12 : (∑ i ∈ Ico 115 323, mixedSpatial i) = 27978168462 := @addGroup 307 16 24321742964 3656425498 (by decide) costThrough11 cost12
private theorem cost13 : costGroup 323 16 = 2977728062 := by decide +kernel
private theorem costThrough13 : (∑ i ∈ Ico 115 339, mixedSpatial i) = 30955896524 := @addGroup 323 16 27978168462 2977728062 (by decide) costThrough12 cost13
private theorem cost14 : costGroup 339 16 = 2886791989 := by decide +kernel
private theorem costThrough14 : (∑ i ∈ Ico 115 355, mixedSpatial i) = 33842688513 := @addGroup 339 16 30955896524 2886791989 (by decide) costThrough13 cost14
private theorem cost15 : costGroup 355 16 = 2603306999 := by decide +kernel
private theorem costThrough15 : (∑ i ∈ Ico 115 371, mixedSpatial i) = 36445995512 := @addGroup 355 16 33842688513 2603306999 (by decide) costThrough14 cost15
private theorem cost16 : costGroup 371 16 = 2823686948 := by decide +kernel
private theorem costThrough16 : (∑ i ∈ Ico 115 387, mixedSpatial i) = 39269682460 := @addGroup 371 16 36445995512 2823686948 (by decide) costThrough15 cost16
private theorem cost17 : costGroup 387 16 = 3003598644 := by decide +kernel
private theorem costThrough17 : (∑ i ∈ Ico 115 403, mixedSpatial i) = 42273281104 := @addGroup 387 16 39269682460 3003598644 (by decide) costThrough16 cost17
private theorem cost18 : costGroup 403 16 = 2721141970 := by decide +kernel
private theorem costThrough18 : (∑ i ∈ Ico 115 419, mixedSpatial i) = 44994423074 := @addGroup 403 16 42273281104 2721141970 (by decide) costThrough17 cost18
private theorem cost19 : costGroup 419 16 = 2374398258 := by decide +kernel
private theorem costThrough19 : (∑ i ∈ Ico 115 435, mixedSpatial i) = 47368821332 := @addGroup 419 16 44994423074 2374398258 (by decide) costThrough18 cost19
private theorem cost20 : costGroup 435 16 = 2412632801 := by decide +kernel
private theorem costThrough20 : (∑ i ∈ Ico 115 451, mixedSpatial i) = 49781454133 := @addGroup 435 16 47368821332 2412632801 (by decide) costThrough19 cost20
private theorem cost21 : costGroup 451 16 = 2686617278 := by decide +kernel
private theorem costThrough21 : (∑ i ∈ Ico 115 467, mixedSpatial i) = 52468071411 := @addGroup 451 16 49781454133 2686617278 (by decide) costThrough20 cost21
private theorem cost22 : costGroup 467 16 = 3306365725 := by decide +kernel
private theorem costThrough22 : (∑ i ∈ Ico 115 483, mixedSpatial i) = 55774437136 := @addGroup 467 16 52468071411 3306365725 (by decide) costThrough21 cost22
private theorem cost23 : costGroup 483 16 = 4139689023 := by decide +kernel
private theorem costThrough23 : (∑ i ∈ Ico 115 499, mixedSpatial i) = 59914126159 := @addGroup 483 16 55774437136 4139689023 (by decide) costThrough22 cost23
private theorem cost24 : costGroup 499 16 = 6514872585 := by decide +kernel
private theorem costThrough24 : (∑ i ∈ Ico 115 515, mixedSpatial i) = 66428998744 := @addGroup 499 16 59914126159 6514872585 (by decide) costThrough23 cost24
private theorem cost25 : costGroup 515 16 = 7468450782 := by decide +kernel
private theorem costThrough25 : (∑ i ∈ Ico 115 531, mixedSpatial i) = 73897449526 := @addGroup 515 16 66428998744 7468450782 (by decide) costThrough24 cost25
private theorem cost26 : costGroup 531 12 = 8655270358 := by decide +kernel
private theorem costThrough26 : (∑ i ∈ Ico 115 543, mixedSpatial i) = 82552719884 := @addGroup 531 12 73897449526 8655270358 (by decide) costThrough25 cost26

theorem mixedSpatial_exact :
    (∑ i ∈ Ico 115 543,mixedSpatial i) = 82552719884 := costThrough26

theorem mixedSpatial_total :
    (∑ i ∈ Ico 115 543,mixedSpatial i) ≤ 87064641671 :=
  mixedSpatial_exact.trans_le (by decide)

theorem mixedSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^4576≤(n^2+2*n)^4)
    (hi : i∈Ico 115 543) :
    |halfTentRectangle n A (upperModuli 462 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (mixedSpatial i)*halfTableVolume n 462 := by
  have q := terminal_q_large hi
  have fit : mixedCut i ≤ lastBit (level i)+1 := by unfold mixedCut lastBit; omega
  have big : 9 ≤ level i := by omega
  have term := terminal_sound_at_1144 theta hn side height hi
  rw [← terminalLoss_interval hi] at term
  apply marked_sound_of_two_parts_height (L:=1143) (H:=1144) theta (by decide)
    (show i ∈ anchor.bits from hi) hn big fit (by decide)
    (prefix_sound_at_1144 theta hn side height hi) term

#print axioms mixedSpatial_exact
#print axioms mixedSpatial_sound

end OppermannP2.D9Terminal.H1144
