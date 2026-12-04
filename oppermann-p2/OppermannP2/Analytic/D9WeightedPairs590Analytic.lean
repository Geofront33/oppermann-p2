import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked0
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked16
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked32
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked48
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked64
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked80
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked96
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked112
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked128
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked144
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked160
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked176
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked192
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked208
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked224
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked240
import OppermannP2.Analytic.D9WeightedPairs590Analytic.Checked256

/-! The score-2360 analytic pair refund, reused throughout the band. -/

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 SievePointwise
open AdaptiveD9VariableReadouts (at_index pairBox)
open AdaptiveD9CompactRows.All (pairBank)
open AdaptivePairRepriced (Choice)
open FineD9 (ledgerPairs primePairBit)
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem checkedIndex (i : Fin 267) : checkedChoice i.val := by
  by_cases before16 : i.val < 16
  · exact at_index checked0 (by omega) before16
  by_cases before32 : i.val < 32
  · exact at_index checked16 (by omega) before32
  by_cases before48 : i.val < 48
  · exact at_index checked32 (by omega) before48
  by_cases before64 : i.val < 64
  · exact at_index checked48 (by omega) before64
  by_cases before80 : i.val < 80
  · exact at_index checked64 (by omega) before80
  by_cases before96 : i.val < 96
  · exact at_index checked80 (by omega) before96
  by_cases before112 : i.val < 112
  · exact at_index checked96 (by omega) before112
  by_cases before128 : i.val < 128
  · exact at_index checked112 (by omega) before128
  by_cases before144 : i.val < 144
  · exact at_index checked128 (by omega) before144
  by_cases before160 : i.val < 160
  · exact at_index checked144 (by omega) before160
  by_cases before176 : i.val < 176
  · exact at_index checked160 (by omega) before176
  by_cases before192 : i.val < 192
  · exact at_index checked176 (by omega) before192
  by_cases before208 : i.val < 208
  · exact at_index checked192 (by omega) before208
  by_cases before224 : i.val < 224
  · exact at_index checked208 (by omega) before224
  by_cases before240 : i.val < 240
  · exact at_index checked224 (by omega) before240
  by_cases before256 : i.val < 256
  · exact at_index checked240 (by omega) before256
  exact at_index checked256 (by omega) i.isLt

private def choices : List Choice := List.ofFn (fun i : Fin 267 => pairData[i.val]!)

private def keyList : List (ℕ×ℕ) := choices.map pairBox

private noncomputable def keys : Finset (ℕ×ℕ) := keyList.toFinset

private def keyCode (b : ℕ×ℕ) : ℕ := 1024*b.1+b.2

private def strictSteps : List ℕ → Bool
  | [] => true
  | a::rest => (rest.head?.map fun b => decide (a<b)).getD true && strictSteps rest

private theorem strictSteps_sound (rows : List ℕ) (checked : strictSteps rows=true) :
    rows.Pairwise (·<·) := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have measured : decide (a<b) && strictSteps (b::tail)=true := checked
      obtain ⟨first,remaining⟩ := Bool.and_eq_true_iff.mp measured
      have order := ih remaining
      apply List.pairwise_cons.mpr ⟨?_,order⟩
      intro x member
      rcases List.mem_cons.mp member with rfl|inTail
      · exact of_decide_eq_true first
      · exact Nat.lt_trans (of_decide_eq_true first) ((List.pairwise_cons.mp order).1 _ inTail)

private theorem keyOrder : strictSteps (keyList.map keyCode)=true := by decide +kernel

private theorem distinctKeys : keyList.Nodup :=
  List.Nodup.of_map keyCode ((strictSteps_sound _ keyOrder).imp (fun h => Nat.ne_of_lt h))

private def credit (b : ℕ×ℕ) : ℕ :=
  match choices.find? (fun c => pairBox c == b) with
  | some c => AdaptiveD9CompactPairBanks.price 256 2361 1153 c
  | none => 0

private theorem choiceAmount : 77062170577 ≤
    (choices.map (AdaptiveD9CompactPairBanks.price 256 2361 1153)).sum := by decide +kernel

private theorem foundChoice (c : Choice) (member : c∈choices) :
    choices.find? (fun other => pairBox other == pairBox c)=some c := by
  cases found : choices.find? (fun other => pairBox other == pairBox c) with
  | none => exact (List.find?_eq_none.mp found c member (by simp)).elim
  | some other =>
    have key : pairBox other = pairBox c := beq_iff_eq.mp
      (List.find?_some (p:=fun other => pairBox other == pairBox c) found)
    exact congrArg some (List.inj_on_of_nodup_map distinctKeys (List.mem_of_find?_eq_some found) member key)

private theorem mappedCredits : keyList.map credit =
    choices.map (AdaptiveD9CompactPairBanks.price 256 2361 1153) := by
  rw [keyList,List.map_map]
  apply List.map_congr_left
  intro c member
  change credit (pairBox c) = AdaptiveD9CompactPairBanks.price 256 2361 1153 c
  simp only [credit,foundChoice c member]

private theorem paid : 77062170577 ≤ ∑ b ∈ keys, credit b := by
  rw [keys,List.sum_toFinset _ distinctKeys,mappedCredits]
  exact choiceAmount

private def shapeValid (c : Choice) : Prop :=
  if c.p≤66 then AdaptiveD9CompactPairBanks.Checked pairBank 2360 256 2361 1153 c
  else AnalyticPairHigh.Checked 2360 256 2361 1153 c

private theorem validMember (c : Choice) (member : c∈choices) : shapeValid c := by
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp member
  have checked := checkedIndex i
  change shapeValid (pairData[i.val]!) at checked
  exact (congrArg shapeValid eq).mp checked

private theorem soundChoice {n A : ℕ} (hn : 1999≤n) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤(n^2+2*n)^4) (c : Choice) (checked : shapeValid c) :
    (AdaptiveD9CompactPairBanks.price 256 2361 1153 c:ℝ)*((1153:ℕ):ℝ)*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs 256 2361 1153 with primePairBit r=(c.p,c.q),
        SieveMass.pairRefundMass n A ((2361:ℕ):ℝ) ((1153:ℕ):ℝ) r := by
  by_cases low : c.p≤66
  · simp only [shapeValid,low,ite_true] at checked
    exact AdaptiveD9CompactPairBanks.sound pairBank (Z:=256) (J:=2361) (Y:=1153) (a:=2360)
      hn side height (by decide) c checked
  · simp only [shapeValid,low,ite_false] at checked
    exact AnalyticPairHigh.sound (Z:=256) (J:=2361) (Y:=1153) (a:=2360)
      hn side height (by decide) c checked

private theorem refund_anchor {n A : ℕ} (hn : 1999≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤(n^2+2*n)^4) :
    (77062170577:ℝ)*1153*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund 2361 1153 m := by
  have combined := analyticRefund_of_boxes (Z:=256) (J:=2361) (Y:=1153) (n:=n) (A:=A)
    one keys credit (fun b _ => ?_) paid
  · simpa only [Nat.cast_ofNat] using combined
  unfold credit
  split
  · rename_i c found
    have member := List.mem_of_find?_eq_some found
    have box : pairBox c = b :=
      beq_iff_eq.mp (List.find?_some (p:=fun c => pairBox c == b) found)
    rw [←box,pairBox]
    have sound := soundChoice hn side height c (validMember c member)
    rw [Finset.filter_congr_decidable (ledgerPairs 256 2361 1153) (fun r => primePairBit r=(c.p,c.q))]
    exact sound
  · simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))

theorem refund2360 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) (past : 2361≤J) :
    (77062170577:ℝ)*1153*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1153 m := by
  have hn := (by decide : 1999≤2^48).trans large
  have score : 2^2360≤(n^2+2*n)^4 := by rwa [←window_x]
  have gap : (2361:ℝ)-1153 ≤ (J:ℝ)-1153 := sub_le_sub_right (Nat.cast_le.mpr past) _
  have here := analyticRefund_reuse (Y:=1153) gap (refund_anchor hn one side score)
  simpa only [show 77062170577*1153/1153 = (77062170577:ℕ) by decide,Nat.cast_ofNat] using here

#print axioms refund2360

end OppermannP2.D9Terminal.H590Analytic
