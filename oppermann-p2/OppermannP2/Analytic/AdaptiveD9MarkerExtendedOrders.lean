import OppermannP2.Analytic.AdaptiveD9VariableOrders
import OppermannP2.Analytic.AdaptivePackedAdvance

/-! Reuse the checked marker order prefix and certify only the newly needed rows. -/

namespace OppermannP2.AdaptiveD9VariableOrders.MarkerExtended

open AdaptivePackedMasks AdaptiveReplay LegendreP2.FiniteSieve.SimdWords
open private get from OppermannP2.Analytic.AdaptiveD9VariableOrders
open private Marker.legal from OppermannP2.Analytic.AdaptiveD9VariableOrders

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

abbrev last : ℕ := 248

private def suffix : Bank := d9OrderBank% 1001, 216, 240, "data/d9-marker-orders-216-240.tsv"
private def after240 : Bank := d9OrderBank% 1001, 241, 248, "data/d9-marker-orders-241-248.tsv"

def plan (v : ℕ) (up : Bool) : List Run :=
  if v≤Marker.last then Marker.plan v up
  else if v≤240 then get suffix 216 v up else get after240 241 v up

def orders : Orders := ordersFromRuns plan

def mask (K v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask K up wanted (plan v up)

private theorem suffix_legal : ∀ t : Fin 25, ∀ b : Bool,
    legalRuns (216+t.val) b (plan (216+t.val) b)=true := by decide +kernel

private theorem after240_legal : ∀ t : Fin 8, ∀ b : Bool,
    legalRuns (241+t.val) b (plan (241+t.val) b)=true := by decide +kernel

theorem prefixMask {v : ℕ} (before : v≤Marker.last) (K : ℕ) (up : Bool) (wanted : Option ℕ) :
    mask K v up wanted=Marker.mask K v up wanted := by
  simp only [mask,Marker.mask,plan,ite_eq_left before]

theorem masksCorrect {K v j : ℕ} (lo : 1≤v) (hi : v≤last) (inside : j<K)
    (up : Bool) (wanted : Option ℕ) :
    digit (mask K v up wanted) j=if choose orders v up j=wanted then radix-1 else 0 := by
  apply digit_orderMask (data:=plan) _ inside wanted
  change v ≤ 248 at hi
  by_cases before : v≤Marker.last
  · have earlier := Marker.legal ⟨v-1, by change v-1 < 215; change v ≤ 215 at before; omega⟩ up
    rw [Nat.sub_add_cancel lo] at earlier
    simpa only [plan,ite_eq_left before] using earlier
  · change ¬ v ≤ 215 at before
    by_cases middle : v≤240
    · have check := suffix_legal ⟨v-216, by omega⟩ up
      rwa [show 216+(v-216)=v by omega] at check
    · have check := after240_legal ⟨v-241, by omega⟩ up
      rwa [show 241+(v-241)=v by omega] at check

theorem advance_prefix {columns start count : ℕ} (before : start+count≤Marker.last)
    (coeff : AdaptiveProfiles.Coefficients) (kind : ℕ → AdaptivePackedStep.Output)
    (seed : HalfTable.Packed.Rows) :
    AdaptivePackedAdvance.advance columns (mask columns) coeff kind start count seed=
      AdaptivePackedAdvance.advance columns (Marker.mask columns) coeff kind start count seed := by
  apply AdaptivePackedAdvance.advance_congr_masks
  intro v _ upper
  exact funext fun up => funext fun wanted => prefixMask (upper.trans before) columns up wanted

#print axioms masksCorrect
#print axioms advance_prefix

end OppermannP2.AdaptiveD9VariableOrders.MarkerExtended
