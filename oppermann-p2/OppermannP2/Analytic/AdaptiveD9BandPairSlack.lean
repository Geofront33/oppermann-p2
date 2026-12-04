import OppermannP2.Analytic.AdaptiveD9BandPairExpression
import OppermannP2.Analytic.AdaptiveD9BandMarkerSlack

/-! A uniform pair-price rounding budget follows from the two axis
density caps and the fifteen-slab structure of the fixed routes. -/

namespace OppermannP2.AdaptivePairSpatialWord

open BrunBudget
open private root_le productWord_mono from OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
open private prime_density_cap real_root_cap from OppermannP2.Analytic.AdaptiveD9BandMarkerSlack
open private pairModesSlack from OppermannP2.Analytic.AdaptiveD9BandPairModel
open private tailExpression from OppermannP2.Analytic.AdaptiveD9BandPairExpression

set_option Elab.async false
set_option maxHeartbeats 0

private theorem rectangle_slack_cap (left : Bool) {rho tau : ℕ} (rh : rho≤unit/32) (th : tau≤unit/32) :
    pairRectangleSlack left rho tau ≤ 3 := by
  let O := (upperRoot (productWord rho tau*unit):ℝ)/unit
  let R := (upperRoot (rho*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (rho*unit)*unit):ℝ)/unit
  have outer : upperRoot (productWord rho tau*unit)≤unit/32 := root_le
    ((Nat.mul_le_mul_right _ (productWord_mono rh th)).trans (by decide))
  have first : upperRoot (rho*unit)≤unit/4 := root_le
    ((Nat.mul_le_mul_right _ rh).trans (by decide))
  have second : upperRoot (upperRoot (rho*unit)*unit)≤unit/2 := root_le
    ((Nat.mul_le_mul_right _ first).trans (by decide))
  have op : 0≤O := by unfold O; positivity
  have ob : O≤1/32 := (real_root_cap outer).trans (by norm_num [unit])
  have rb : R≤1/4 := (real_root_cap first).trans (by norm_num [unit])
  have sb : S≤1/2 := (real_root_cap second).trans (by norm_num [unit])
  cases left
  · have mode : pairModesSlack rho 100 100 100≤42 := by
      unfold pairModesSlack
      change ((2*(255/100)+1)*(100/100)+1)+
        (((2*(66/10)+1)*(100/100)+1)*R+1)+(((2*(2782/100)+1)*(100/100)+1)*S+1) ≤ _
      linarith only [rb,sb]
    have est := mul_le_mul mode ob op (by norm_num : (0:ℝ)≤42)
    change (pairModesSlack rho 100 100 100*O+1)*(77/100)+1≤3
    linarith only [est]
  · have mode : pairModesSlack rho 77 62 71≤42 := by
      unfold pairModesSlack
      change ((2*(255/100)+1)*(77/100)+1)+
        (((2*(66/10)+1)*(62/100)+1)*R+1)+(((2*(2782/100)+1)*(71/100)+1)*S+1) ≤ _
      linarith only [rb,sb]
    have est := mul_le_mul mode ob op (by norm_num : (0:ℝ)≤42)
    change pairModesSlack rho 77 62 71*O+1≤3
    linarith only [est]

private theorem prefix_slack_cap (left : Bool) {p t rho tau : ℕ} (rh : rho≤unit/32) (th : tau≤unit/32) :
    (prefixExpression p t rho tau left).slack≤4 := by
  cases left
  · exact (rectangle_slack_cap false th rh).trans (by norm_num)
  · have bound := rectangle_slack_cap true rh th
    change pairRectangleSlack true rho tau*(867/1000)+1≤4
    linarith only [bound]

private theorem twoBits_slack_cap (route : TailChoice) {p t rho tau : ℕ} (rh : rho≤unit/32) (th : tau≤unit/32) :
    (twoBitsExpression p t rho tau route).slack≤6 := by
  have half : ceilDiv tau 2 ≤ unit/32 := (show ceilDiv tau 2 ≤ tau by unfold ceilDiv; omega).trans th
  have orientation (left : Bool) (j w : ℕ) (fit : w≤unit/32) :
      (if left then PairExpression.rectangle true p j rho w else .rectangle false j p w rho).slack≤3 := by
    cases left
    · exact rectangle_slack_cap false fit rh
    · exact rectangle_slack_cap true rh fit
  cases route with
  | separate lower upper =>
    have a := orientation lower t tau th
    have b := orientation upper (t+1) (ceilDiv tau 2) half
    unfold twoBitsExpression
    exact (add_le_add a b).trans (by norm_num)
  | bothLeft =>
    have a := rectangle_slack_cap true rh th
    have b := rectangle_slack_cap true rh half
    change (pairRectangleSlack true rho tau+pairRectangleSlack true rho (ceilDiv tau 2))*(((72*867:ℕ):ℝ)/100000)+1≤6
    linarith only [a,b]
  | bothRight =>
    have a := rectangle_slack_cap false th rh
    have b := rectangle_slack_cap false half rh
    change (pairRectangleSlack false tau rho+pairRectangleSlack false (ceilDiv tau 2) rho)*(72/100)+1≤6
    linarith only [a,b]

private theorem tail_slack_cap {p q level : ℕ} (hp : 48≤p) (hq : 48≤q)
    (support : ℕ→ℕ) (route : ℕ→TailChoice) (cells : List ℕ)
    (supportCap : ∀ k∈cells, support k≤unit) :
    (tailExpression p q level support route cells).slack≤6*(cells.length:ℝ) := by
  induction cells with
  | nil => simp [tailExpression,PairExpression.slack]
  | cons k ks ih =>
    have left : AdaptivePairD6Words.primeWord p≤unit/32 := prime_density_cap hp
    have right : AdaptivePairD6Words.primeWord q≤unit/32 := prime_density_cap hq
    have rho : productWord (AdaptivePairD6Words.primeWord q) (support k)≤unit/32 :=
      (productWord_mono right (supportCap k (List.mem_cons_self ..))).trans (by decide)
    have term := twoBits_slack_cap (p:=p) (t:=q+level/4-k) (route k) left rho
    have rest := ih (fun j hj => supportCap j (List.mem_cons_of_mem k hj))
    by_cases empty : support k=0
    · simp only [tailExpression,empty,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [rest]
    · simp only [tailExpression,empty,ite_false,PairExpression.slack,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [term,rest]

theorem spatialExpression_slack_of_norm {Z p q level : ℕ} {norm : ℝ}
    (upper : ((fractionWord (62*Z) 100):ℝ)/unit≤norm) (hp : 48≤p) (hq : 48≤q)
    (support : ℕ→ℕ) (route : PairChoice) (supportCap : ∀ k ∈ List.Ico 1 16,support k≤unit) :
    (spatialExpression Z p q level support route).slack≤105*norm+1 := by
  have prefixBound : (prefixExpression p (q+level/4-15) (AdaptivePairD6Words.primeWord p)
      (AdaptivePairD6Words.primeWord q) route.prefixLeft).slack≤4 :=
    prefix_slack_cap (p:=p) (t:=q+level/4-15) route.prefixLeft
    (prime_density_cap hp) (prime_density_cap hq)
  have tailBound := tail_slack_cap (level:=level) hp hq support route.tail (List.Ico 1 16) supportCap
  have len : (List.Ico 1 16).length=15 := by decide
  rw [len] at tailBound
  norm_num at tailBound
  have cap : (prefixExpression p (q+level/4-15) (AdaptivePairD6Words.primeWord p)
      (AdaptivePairD6Words.primeWord q) route.prefixLeft).slack*(7/2)+1+
      (tailExpression p q level support route.tail (List.Ico 1 16)).slack≤105 := by
    linarith only [prefixBound,tailBound]
  have cost := mul_le_mul cap upper (by positivity) (by norm_num : (0:ℝ)≤105)
  unfold spatialExpression
  dsimp only [PairExpression.slack]
  linarith only [cost]

theorem spatialExpression_slack_cap {p q level : ℕ} (hp : 48≤p) (hq : 48≤q)
    (support : ℕ→ℕ) (route : PairChoice) (supportCap : ∀ k ∈ List.Ico 1 16,support k≤unit) :
    (spatialExpression 194 p q level support route).slack≤12706 := by
  have upper : ((fractionWord (62*194) 100):ℝ)/unit≤121 := by norm_num [fractionWord,ceilDiv,unit]
  simpa only [show (105:ℝ)*121+1=12706 by norm_num] using
    spatialExpression_slack_of_norm upper hp hq support route supportCap

#print axioms spatialExpression_slack_of_norm
#print axioms spatialExpression_slack_cap

end OppermannP2.AdaptivePairSpatialWord
