import JointPivotSupport
import PivotPhysicalEnvelope
import PivotSmoothRows
import OccupiedWindowDensity
import Batteries.Tactic.OpenPrivate

/-! The joint area and stop losses reconstructed from an actual passing
short row of the identity rectangle. Common factors between the two axes
are retained throughout the score calculation. -/

namespace OppermannP2.JointPivotPhysical1077

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (charge delta law)
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet product primeWord)
open ScoreSievePhysicalPackets (rowWord columnWord mark)
open ScoreSieveScoreGeometry (scoreSum scoreSum_append scoreSum_cons scoreSum_nil scaledIntCharge)
open ScoreSievePhysicalFootprint (eulerCharge charge_rounding)
open HeadTailPhysicalCuts (suffixMode)
open ShiftedTailTransport PivotRectangleSupport
open PivotPhysicalEnvelope JointPivotSupport
open private short_read_at long_read_at from ShiftedTailTransport
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open private score_sum_le_log_prod from OccupiedWindowDensity
open scoped Classical

noncomputable section

def degree (checked : Bool) : ℝ := if checked then 2 else 1
def suffixDegree (checked : Bool) : ℝ := if checked then 2 else 3
def center (checked : Bool) : ℝ := if checked then 0.0352 else 0.0528
def shortLoss (checked : Bool) (h : ℝ) (j : ℕ) : ℝ := (0.1056+center checked)*h-j
def areaLoss (h : ℝ) (x : Cell) : ℝ := 0.55*h-(x.1:ℝ)-x.2
def roundingSlope : ℝ := (1.000456-1)*0.55
def frozenWidth (k l : ℕ) : ℝ := max roundingSlope
  (((k:ℝ)+1-max 0 ((l:ℝ)-2-roundingSlope*1077))/1077)

def chargeSlack (n m c : ℕ) (rest : List ℕ) : ℝ :=
  (0.55:ℝ)*logReference n-
    ((log (mark n c:ℝ)+scoreSum eulerCharge (columnWord n c))+
      eulerCharge (headPrime m)+eulerCharge (pivotPrime m)+scoreSum eulerCharge rest)

def quotientLog (m : ℕ) (x : Cell) : ℝ :=
  (x.2:ℝ)*log 2-log (headPrime m:ℝ)-log (pivotPrime m:ℝ)

private theorem degree_nonneg (checked : Bool) : 0 ≤ degree checked := by
  cases checked <;> norm_num [degree]

private theorem center_identity (checked : Bool) : 0.1056 = (degree checked+1)*center checked := by
  cases checked <;> norm_num [degree,center]

private theorem log_at_box {a j : ℕ} (box : a ∈ Ico (2^j) (2*2^j)) :
    (j:ℝ)*log 2 ≤ log (a:ℝ) ∧ log (a:ℝ) < ((j:ℝ)+1)*log 2 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp box
  have pos : (0:ℝ)<a := by exact_mod_cast (show 0<a from (by positivity : 0<2^j).trans_le lo)
  have axis (k : ℕ) : log ((2^k:ℕ):ℝ)=(k:ℝ)*log 2 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have low : log ((2^j:ℕ):ℝ) ≤ log (a:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast lo)
  have high : log (a:ℝ) < log ((2^(j+1):ℕ):ℝ) :=
    log_lt_log pos (by exact_mod_cast (show a<2^(j+1) by simpa only [pow_succ,mul_comm] using hi))
  rw [axis] at low high
  simpa only [Nat.cast_succ] using And.intro low high

private theorem column_product (n : ℕ) {c : ℕ} (sf : Squarefree c) :
    mark n c*(columnWord n c).prod=c := by
  change product (c.primeFactors \ ordinarySet (reference n)) *
    (primeWord (c.primeFactors ∩ ordinarySet (reference n))).prod=c
  rw [OccupiedSupport.word_product]
  unfold product
  rw [mul_comm,prod_inter_mul_prod_sdiff]
  exact Nat.prod_primeFactors_of_squarefree sf

structure StoppedRow (n m c : ℕ) (h : ℝ) (x : Cell) (rest : List ℕ) : Prop where
  word : rowWord m = headPrime m :: pivotPrime m :: rest
  factor : headPrime m * pivotPrime m * rest.prod = m
  ordinary : ∀ q ∈ [headPrime m] ++ columnWord n c ++ pivotPrime m :: rest,
    q ∈ ordinarySet (reference n)
  slackLower : max 0 ((areaLoss h x-2-roundingSlope*h)*log 2) ≤ chargeSlack n m c rest
  slackUpper : chargeSlack n m c rest ≤ areaLoss h x*log 2
  pivotFloor : center (suffixMode n c)*logReference n-shortLoss (suffixMode n c) h x.2*log 2+
    chargeSlack n m c rest ≤ eulerCharge (pivotPrime m)
  headCeil : eulerCharge (headPrime m) ≤ center (suffixMode n c)*logReference n+
    degree (suffixMode n c)*(shortLoss (suffixMode n c) h x.2*log 2-chargeSlack n m c rest)
  bandOrder : ∀ q∈headPrime m :: pivotPrime m :: columnWord n c,
    eulerCharge (pivotPrime m) ≤ eulerCharge q ∧ eulerCharge q ≤ eulerCharge (headPrime m)
  pairCharge : eulerCharge (headPrime m)+degree (suffixMode n c)*eulerCharge (pivotPrime m) ≤
    0.1056*logReference n
  suffixCharge : ∀ q∈rest, suffixDegree (suffixMode n c)*eulerCharge q ≤
    scoreSum eulerCharge rest+chargeSlack n m c rest
  residualCharge : scoreSum eulerCharge rest+chargeSlack n m c rest ≤
    (0.1056-center (suffixMode n c))*logReference n+shortLoss (suffixMode n c) h x.2*log 2-
      chargeSlack n m c rest
  residualUpper : log (rest.prod:ℝ) ≤ quotientLog m x+log 2

set_option maxHeartbeats 700000 in
/-- One physical readout for all short rows with a head and a stop,
for either parity of the stop test. -/
theorem stopped_row {n s m c : ℕ} {terminal : ℕ → ℤ} {x : Cell} {h : ℝ}
    {C : Cuts n false} (chart : RetainsTests n s 0.4444 terminal x C)
    (height : 1077 ≤ h) (scale : logReference n = h*log 2) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q)
    (hm : m∈tailRowsAt n 0.4444 terminal x) (hc : c∈tailColsAt n 0.4444 terminal x false)
    (test : testsAt n s 0.4444 terminal C m c) : ∃ rest, StoppedRow n m c h x rest := by
  let L := logReference n
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have l1 : 1 ≤ L := by
    change 1 ≤ logReference n
    rw [scale]
    linarith only [mul_le_mul_of_nonneg_right height l2.le,Real.log_two_gt_d9]
  obtain ⟨rest,word,markPos,b0,gross,ordinary,order,route,passed,envelope⟩ :=
    passing_pair_envelope chart l1 large choices hm hc test
  let head := headPrime m
  let pivot := pivotPrime m
  let mid := columnWord n c
  let H := eulerCharge head
  let T := eulerCharge pivot
  let V := scoreSum eulerCharge rest
  let G := log (mark n c:ℝ)+scoreSum eulerCharge mid
  let D := chargeSlack n m c rest
  let checked := suffixMode n c
  let ν := degree checked
  let Z := areaLoss h x
  let F := shortLoss checked h x.2*log 2
  let A := center checked*L
  let gap := (0.1056:ℝ)*L
  let xs := [head]++mid++pivot::rest
  have ν0 : 0 ≤ ν := degree_nonneg checked
  have centerEq : gap=(ν+1)*A := by
    change (0.1056:ℝ)*L=(degree checked+1)*(center checked*L)
    rw [←mul_assoc,←center_identity]
  obtain ⟨rowData,mbox,_,_⟩ := short_read_at large hm
  obtain ⟨col,_,cbox,_,_⟩ := long_read_at large hc
  obtain ⟨mlo,mhi⟩ := log_at_box mbox
  obtain ⟨clo,chi⟩ := log_at_box cbox
  have rowProd : (rowWord m).prod=m :=
    (OccupiedSupport.word_product _).trans (Nat.prod_primeFactors_of_squarefree rowData.2.1)
  have factor : head*pivot*rest.prod=m := by rw [word,List.prod_cons,List.prod_cons] at rowProd; simpa only [mul_assoc] using rowProd
  have prodEq : mark n c*xs.prod=m*c := by
    have colProd := column_product n col.2
    unfold xs
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    calc
      _ = (head*pivot*rest.prod)*(mark n c*mid.prod) := by ring
      _ = _ := by rw [factor,colProd]
  have oddOrd (q : ℕ) (hq : q∈xs) : 3 ≤ q := (mem_ordinarySet.mp (ordinary q hq)).2.1
  have h3 := oddOrd head (by simp [xs])
  have t3 := oddOrd pivot (by simp [xs])
  have restOdd (q : ℕ) (hq : q∈rest) : 3 ≤ q := oddOrd q (by simp [xs,hq])
  have hp : (0:ℝ)<head := by exact_mod_cast (show 0<head by omega)
  have tp : (0:ℝ)<pivot := by exact_mod_cast (show 0<pivot by omega)
  have rp : (0:ℝ)<rest.prod := by
    exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun q hq => (by decide : 1≤3).trans (restOdd q hq))
  have xp : (0:ℝ)<xs.prod := by
    exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun q hq => (by decide : 1≤3).trans (oddOrd q hq))
  have mp : (0:ℝ) < (m:ℝ) := by exact_mod_cast rowData.1
  have cp : (0:ℝ) < (c:ℝ) := by exact_mod_cast col.1
  have markP : (0:ℝ) < (mark n c:ℝ) := by exact_mod_cast markPos
  have chargeEq : log (mark n c:ℝ)+scoreSum eulerCharge xs=G+H+T+V := by
    simp only [xs,scoreSum_append,scoreSum_cons,scoreSum_nil,add_zero,G,H,T,V]
    ring
  have logEq : log (m:ℝ)+log (c:ℝ) = log (mark n c:ℝ)+log (xs.prod:ℝ) := by
    rw [←log_mul mp.ne' cp.ne',←log_mul markP.ne' xp.ne',←Nat.cast_mul,←Nat.cast_mul,prodEq]
  have rowEq : log (m:ℝ)=log (head:ℝ)+log (pivot:ℝ)+log (rest.prod:ℝ) := by
    rw [←log_mul hp.ne' tp.ne',←log_mul (mul_pos hp tp).ne' rp.ne',←Nat.cast_mul,←Nat.cast_mul,factor]
  obtain ⟨d0,cross,thin,pair⟩ := routed_charge_margins b0 gross route envelope
  have d0' : 0 ≤ D := d0
  have cross' : 0.4444*L < G+T := cross
  have gapRead : 0.55*L-0.4444*L=gap := by unfold gap; ring
  have pair' : H+V < gap-D := by rw [←gapRead]; exact pair
  have thin' : H+T < gap := by rw [←gapRead]; exact thin
  have ordered : List.Pairwise (fun p q => eulerCharge q ≤ eulerCharge p) (head::(mid++pivot::rest)) :=
    order.imp fun ord => mul_le_mul_of_nonneg_left (by exact_mod_cast ord) (by norm_num [delta])
  have hmax := (List.pairwise_cons.mp ordered).1
  have middleOrder := List.pairwise_append.mp (List.pairwise_cons.mp ordered).2
  have pmax := (List.pairwise_cons.mp middleOrder.2.1).1
  have th : T ≤ H := hmax pivot (by simp)
  have cubic := charged_suffix_tests (s:=s) rest choices ordinary gross passed
  have spent : G+H = log (mark n c:ℝ)+eulerCharge (headPrime m)+scoreSum eulerCharge (columnWord n c) := by
    unfold G H head mid
    ring
  have pairCap : H+ν*T ≤ gap := by
    by_cases chk : checked=true
    · have q : G+H+3*T ≤ 0.55*L := by rw [spent]; exact cubic.1 chk
      unfold ν degree
      simp only [chk,ite_true]
      unfold gap
      linarith only [q,cross']
    · have ch := Bool.eq_false_of_not_eq_true chk
      simpa only [ν,degree,ch,Bool.false_eq_true,ite_false,one_mul] using thin'.le
  have suffixCap (q : ℕ) (hq : q∈rest) : suffixDegree checked*eulerCharge q ≤ V+D := by
    have tail := pmax q hq
    by_cases chk : checked=true
    · have z : G+H+3*T ≤ 0.55*L := by rw [spent]; exact cubic.1 chk
      have compare := mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ)≤2)
      unfold suffixDegree D chargeSlack
      simp only [chk,ite_true]
      change _ ≤ V+(0.55*L-(G+H+T+V))
      linarith only [z,compare]
    · have ch := Bool.eq_false_of_not_eq_true chk
      obtain ⟨q₀,tail₀,rem⟩ := List.exists_cons_of_ne_nil (show rest ≠ [] from fun e => by simp [e] at hq)
      have z : G+H+T+3*eulerCharge q₀ ≤ 0.55*L := by rw [spent]; exact cubic.2 ch q₀ tail₀ rem
      have compare : eulerCharge q ≤ eulerCharge q₀ := by
        have o := middleOrder.2.1
        rw [rem] at o hq
        rcases List.mem_cons.mp hq with same|later
        · rw [same]
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp o).2).1 _ later
      have scale := mul_le_mul_of_nonneg_left compare (by norm_num : (0:ℝ)≤3)
      unfold suffixDegree D chargeSlack
      simp only [ch,Bool.false_eq_true,ite_false]
      change _ ≤ V+(0.55*L-(G+H+T+V))
      linarith only [z,scale]
  have markLog0 : 0 ≤ log (mark n c:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ mark n c by omega))
  have chargeLo : log (m:ℝ)+log (c:ℝ) ≤ G+H+T+V := by
    rw [logEq,←chargeEq]
    exact add_le_add_right (log_prod_bounds oddOrd).1 _
  have chargeHi : G+H+T+V ≤ 1.000456*(log (m:ℝ)+log (c:ℝ)) := by
    rw [logEq,←chargeEq]
    have b := score_sum_le_log_prod oddOrd
    nlinarith only [b,markLog0]
  have paid : G+H+T+V ≤ 0.55*L := by dsimp only [D,chargeSlack] at d0' ⊢; linarith only [d0']
  have excessRound : G+H+T+V ≤ (log (m:ℝ)+log (c:ℝ))+roundingSlope*h*log 2 := by
    have a := chargeLo.trans paid
    have b := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤1.000456-1)
    rw [show L=h*log 2 from scale] at b
    unfold roundingSlope
    nlinarith only [chargeHi,b]
  have boxEq : (x.1:ℝ)*log 2+(x.2:ℝ)*log 2+Z*log 2=0.55*L := by
    unfold Z areaLoss
    rw [show L=h*log 2 from scale]
    ring
  have areaBounds := area_loss_bounds boxEq (show (G+H+T+V)+D=0.55*L by unfold D chargeSlack; ring)
    (show (x.1:ℝ)*log 2+(x.2:ℝ)*log 2 ≤ log (m:ℝ)+log (c:ℝ) by linarith only [clo,mlo])
    (show log (m:ℝ)+log (c:ℝ) ≤ (x.1:ℝ)*log 2+(x.2:ℝ)*log 2+2*log 2 by
      linarith only [mhi,chi]) chargeLo excessRound d0'
  have slackLo : max 0 ((Z-2-roundingSlope*h)*log 2) ≤ D := by
    convert areaBounds.1 using 2 <;> ring
  have rowCharge : log (m:ℝ) ≤ H+T+V := by
    rw [rowEq]
    have h := (charge_rounding h3).1
    have t := (charge_rounding t3).1
    have v := (log_prod_bounds restOdd).1
    exact add_le_add (add_le_add h t) v
  have lossEq : gap+A-F=(x.2:ℝ)*log 2 := by
    unfold gap A F shortLoss
    rw [show L=h*log 2 from scale]
    ring
  have spanBound := head_and_pivot ν0 centerEq (excess_pos := sub_nonneg.mpr cross'.le)
    (show H+V=gap-D-(G+T-0.4444*L) by unfold gap D chargeSlack H T V G head pivot mid; ring)
    (by rw [lossEq]; exact mlo.trans rowCharge) pairCap
  have bandOrder (q : ℕ) (hq : q∈head::pivot::mid) : T ≤ eulerCharge q ∧ eulerCharge q ≤ H := by
    rcases List.mem_cons.mp hq with same|tail
    · rw [same]; exact ⟨th,le_rfl⟩
    rcases List.mem_cons.mp tail with same|inside
    · rw [same]; exact ⟨le_rfl,th⟩
    exact ⟨middleOrder.2.2 q inside pivot (by simp),hmax q (by simp [inside])⟩
  have residual := (show V+D ≤ gap-H by linarith only [pair']).trans
    (show gap-H ≤ (0.1056-center checked)*L+F-D by
      have h := spanBound.1.trans th
      dsimp only [gap,A] at h ⊢
      linarith only [h])
  have resHi : log (rest.prod:ℝ) ≤ quotientLog m x+log 2 := by unfold quotientLog; linarith only [rowEq,mhi]
  exact ⟨rest,word,factor,ordinary,slackLo,areaBounds.2,spanBound.1,spanBound.2,bandOrder,pairCap,suffixCap,residual,resHi⟩

structure NearRow (n m c : ℕ) (h : ℝ) (x : Cell) (k l : ℕ) (rest : List ℕ) : Prop where
  stopped : StoppedRow n m c h x rest
  band : ∀ q∈headPrime m::pivotPrime m::columnWord n c,
    (center (suffixMode n c)-frozenWidth k l-delta/(1077*log 2))*logReference n ≤ log (q:ℝ) ∧
    log (q:ℝ) ≤ (center (suffixMode n c)+degree (suffixMode n c)*frozenWidth k l)*logReference n
  primePair : log (headPrime m:ℝ)+degree (suffixMode n c)*log (pivotPrime m:ℝ) ≤ 0.1056*logReference n
  quotientFloor : degree (suffixMode n c)*(center (suffixMode n c)-((k:ℝ)+1)/1077)*
    logReference n ≤ quotientLog m x
  smoothJoint : ∀ q∈rest, suffixDegree (suffixMode n c)*log (q:ℝ) ≤
    1.000456*(quotientLog m x+log 2)+((l:ℝ)+1)*log 2
  smoothIndependent : ∀ q∈rest, suffixDegree (suffixMode n c)*log (q:ℝ) ≤
    (0.1056-center (suffixMode n c)+frozenWidth k l)*logReference n
  longFloor : 0.55-(0.1056+center (suffixMode n c))+min 0 ((k:ℝ)-l-1)/1077 ≤ (x.1:ℝ)/h

set_option maxHeartbeats 700000 in
/-- Freeze the prime band, the quotient scale and both smoothness caps in
one pair of short-loss and area-loss coordinates on the entire ray. -/
theorem near_of_stopped {n m c : ℕ} {h : ℝ} {x : Cell} {rest : List ℕ} {k l : ℕ}
    (height : 1077 ≤ h) (scale : logReference n=h*log 2) (rowData : StoppedRow n m c h x rest)
    (shortLo : (k:ℝ) ≤ shortLoss (suffixMode n c) h x.2)
    (shortHi : shortLoss (suffixMode n c) h x.2 ≤ (k:ℝ)+1)
    (areaLo : (l:ℝ) ≤ areaLoss h x) (areaHi : areaLoss h x ≤ (l:ℝ)+1) :
    NearRow n m c h x k l rest := by
  let mode := suffixMode n c
  let a := center mode
  let ν := degree mode
  let D := chargeSlack n m c rest
  let F := shortLoss mode h x.2
  let Z := areaLoss h x
  let L := logReference n
  let f := (k:ℝ)+1
  let e := max 0 ((l:ℝ)-2-roundingSlope*h)
  let u := frozenWidth k l
  have hp : 0 < h := (by norm_num : (0:ℝ)<1077).trans_le height
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have Lscale : L=h*log 2 := scale
  have D0 : 0 ≤ D := (le_max_left _ _).trans rowData.slackLower
  have dr : e*log 2 ≤ D := by
    unfold e
    rw [max_mul_of_nonneg _ _ l2.le,zero_mul]
    exact (max_le_max_left _ (mul_le_mul_of_nonneg_right
      (by change (l:ℝ)-2-roundingSlope*h ≤ Z-2-roundingSlope*h; linarith only [areaLo]) l2.le)).trans rowData.slackLower
  have fh : f/h ≤ f/1077 := div_le_div_of_nonneg_left (by unfold f; positivity) (by norm_num) height
  have frozen := relative_joint_width (h₀:=1077) (f:=f) (l:=(l:ℝ)) (pad:=2) (slope:=roundingSlope)
    (by norm_num) height (by unfold f; positivity)
  have frozen' : f-e ≤ u*h := (div_le_iff₀ hp).mp frozen
  have spanBound : F*log 2-D ≤ u*L := by
    rw [Lscale,←mul_assoc]
    have mx := mul_le_mul_of_nonneg_right frozen' l2.le
    have sf := mul_le_mul_of_nonneg_right shortHi l2.le
    linarith only [dr,mx,sf]
  have Fa : F*log 2 ≤ (f/1077)*L := by
    rw [Lscale,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (shortHi.trans ((div_le_iff₀ hp).mp fh)) l2.le
  have rounding : delta ≤ (delta/(1077*log 2))*L := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos (by norm_num) l2)).mpr
    exact mul_le_mul_of_nonneg_left (by rw [Lscale]; exact mul_le_mul_of_nonneg_right height l2.le)
      (by norm_num [delta])
  have all (q : ℕ) (hq : q∈headPrime m::pivotPrime m::columnWord n c) : 3≤q := by
    apply (mem_ordinarySet.mp (rowData.ordinary q ?_)).2.1
    rcases List.mem_cons.mp hq with same|rem
    · simp [same]
    rcases List.mem_cons.mp rem with same|mid
    · simp [same]
    · simp [mid]
  have n1 : 1 ≤ ν := by cases b : suffixMode n c <;> norm_num [ν,mode,degree,b]
  have s0 : 0 ≤ suffixDegree mode := by cases b : suffixMode n c <;> norm_num [mode,suffixDegree,b]
  have g₀ : 0 ≤ ν := zero_le_one.trans n1
  refine ⟨rowData,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨t,h⟩ := rowData.bandOrder q hq
    obtain ⟨lo,hi⟩ := charge_rounding (all q hq)
    have top := mul_le_mul_of_nonneg_left spanBound g₀
    have p := rowData.pivotFloor
    have k := rowData.headCeil
    change a*L-F*log 2+D ≤ eulerCharge (pivotPrime m) at p
    change eulerCharge (headPrime m) ≤ a*L+ν*(F*log 2-D) at k
    change (a-u-delta/(1077*log 2))*L ≤ log (q:ℝ) ∧ log (q:ℝ) ≤ (a+ν*u)*L
    refine ⟨?_,by nlinarith only [lo,h,k,top]⟩
    calc
      _ = a*L-u*L-(delta/(1077*log 2))*L := by ring
      _ ≤ a*L-(F*log 2-D)-delta := sub_le_sub (sub_le_sub_left spanBound _) rounding
      _ ≤ _ := by linarith only [p,t,hi]
  · have h := (charge_rounding (all (headPrime m) List.mem_cons_self)).1
    have t := (charge_rounding (all (pivotPrime m) (by simp))).1
    exact (add_le_add h (mul_le_mul_of_nonneg_left t g₀)).trans rowData.pairCharge
  · have h := (charge_rounding (all (headPrime m) List.mem_cons_self)).1
    have t := (charge_rounding (all (pivotPrime m) (by simp))).1
    have p := rowData.pivotFloor
    change a*L-F*log 2+D ≤ eulerCharge (pivotPrime m) at p
    have low : a*L-(f/1077)*L ≤ eulerCharge (pivotPrime m) := by linarith only [Fa,p,D0]
    have low' := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr n1)
    have deg := rowData.pairCharge
    change eulerCharge (headPrime m)+ν*eulerCharge (pivotPrime m) ≤ 0.1056*L at deg
    have gapEq : (x.2:ℝ)*log 2=(0.1056+a)*L-F*log 2 := by
      unfold F shortLoss
      rw [Lscale]
      ring
    change ν*(a-f/1077)*L ≤ quotientLog m x
    unfold quotientLog
    rw [gapEq]
    nlinarith only [Fa,low',deg,h,t]
  · intro q hq
    have oddOrd (z : ℕ) (hz : z∈rest) : 3≤z :=
      (mem_ordinarySet.mp (rowData.ordinary z (by simp [hz]))).2.1
    have a := mul_le_mul_of_nonneg_left (charge_rounding (oddOrd q hq)).1 s0
    have b := score_sum_le_log_prod oddOrd
    have c := mul_le_mul_of_nonneg_right areaHi l2.le
    have d := mul_le_mul_of_nonneg_left rowData.residualUpper (by norm_num : (0:ℝ)≤1.000456)
    have v := rowData.suffixCharge q hq
    have slack := rowData.slackUpper
    linarith only [a,b,c,d,v,slack]
  · intro q hq
    have q3 : 3≤q := (mem_ordinarySet.mp (rowData.ordinary q (by simp [hq]))).2.1
    have point := mul_le_mul_of_nonneg_left (charge_rounding q3).1 s0
    have b := rowData.suffixCharge q hq
    have c := rowData.residualCharge
    change suffixDegree mode*log (q:ℝ) ≤ (0.1056-a+u)*L
    dsimp only [a,F,D,L,mode] at spanBound ⊢
    linarith only [point,b,c,spanBound]
  · let d := (k:ℝ)-l-1
    have freeze : (min 0 d/1077)*h ≤ d := by
      by_cases pos : 0≤d
      · simpa only [min_eq_left pos,zero_div,zero_mul] using pos
      · rw [min_eq_right (le_of_not_ge pos)]
        have b := mul_le_mul_of_nonpos_left height
          (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (by norm_num : (0:ℝ)≤1077))
        rw [div_mul_cancel₀ _ (by norm_num : (1077:ℝ)≠0)] at b
        exact b
    have axis : (x.1:ℝ)=(0.55-(0.1056+a))*h+F-Z := by unfold F shortLoss Z areaLoss a; ring
    change 0.55-(0.1056+a)+min 0 d/1077 ≤ (x.1:ℝ)/h
    apply (le_div_iff₀ hp).mpr
    dsimp only [d,F,Z] at freeze axis ⊢
    nlinarith only [freeze,axis,shortLo,areaHi]

theorem passing_near_row {n s m c : ℕ} {terminal : ℕ → ℤ} {x : Cell} {h : ℝ} {k l : ℕ}
    {C : Cuts n false} (chart : RetainsTests n s 0.4444 terminal x C)
    (height : 1077 ≤ h) (scale : logReference n=h*log 2) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (hm : m∈tailRowsAt n 0.4444 terminal x) (hc : c∈tailColsAt n 0.4444 terminal x false)
    (test : testsAt n s 0.4444 terminal C m c)
    (shortLo : (k:ℝ) ≤ shortLoss (suffixMode n c) h x.2)
    (shortHi : shortLoss (suffixMode n c) h x.2 ≤ (k:ℝ)+1)
    (areaLo : (l:ℝ) ≤ areaLoss h x) (areaHi : areaLoss h x ≤ (l:ℝ)+1) :
    ∃ rest, NearRow n m c h x k l rest := by
  obtain ⟨rest,rowData⟩ := stopped_row chart height scale large choices hm hc test
  exact ⟨rest,near_of_stopped height scale rowData shortLo shortHi areaLo areaHi⟩

#print axioms stopped_row
#print axioms passing_near_row

end
end OppermannP2.JointPivotPhysical1077
