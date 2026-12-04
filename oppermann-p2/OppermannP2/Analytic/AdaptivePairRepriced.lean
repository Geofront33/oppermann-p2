import OppermannP2.Analytic.AdaptivePairSliceLedger

/-! A certificate for choosing a different Rosser row in a prime-pair box.
The support words are read from the previously checked profile tables. -/

namespace OppermannP2.AdaptivePairRepriced

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptivePairHarmonic (cut)
open AdaptivePairOrders (orders width)
open AdaptivePairSpatialWord (spatialAt)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open AdaptiveLaneDensity (bin)
open HalfTable (halfTableVolume scale)
open HalfTable.Packed (read)
open AdaptiveWords (profileValue)
open BrunBudget (value)
open private spatial_bound_of_counts from OppermannP2.Analytic.AdaptivePairRestrictedSpatial
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

structure Choice where
  p : ℕ
  q : ℕ
  level : ℕ
  penalty16 : Bool
  error : ℕ
  spatial : ℕ
  support : Array (ℕ×ℕ)
  deriving Inhabited

def candidate (r : Choice) : AdaptivePairCandidates.Candidate :=
  ⟨r.p,r.q,r.level,r.penalty16,0,r.error,r.spatial,0⟩

def profile (r : Choice) (k : ℕ) : ℕ×ℕ := r.support[k-1]?.getD (0,0)

noncomputable def Checked (a : ℕ) (r : Choice) : Prop :=
  47 ≤ r.p ∧ r.p ≤ 61 ∧ r.p < r.q ∧ cut r.q ≤ 1002 ∧
  48 ≤ r.level/4 ∧ r.level < width ∧ r.level % 8 = 0 ∧ r.error ≤ scale ∧
  r.error = read (AdaptivePairError.table r.penalty16 r.p) false r.level ⌈/⌉ 32 ∧
  spatialAt a r.p r.q r.level (fun k => (profile r k).2) = some r.spatial ∧
  ∀ k : Fin 15, AdaptivePairSupportReadout.readout (candidate r) (k.val+1) (profile r (k.val+1)).1 =
    some (profile r (k.val+1)).2

noncomputable instance (a : ℕ) (r : Choice) : Decidable (Checked a r) := by
  unfold Checked
  infer_instance

def price (J Y step : ℕ) (r : Choice) : ℕ :=
  AdaptivePairSliceScore.refundWord J Y r.p r.q step r.error r.spatial

theorem price_sound_at (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A a J Y step : ℕ} (hn : 1999 ≤ n) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (r : Choice) (checked : Checked a r)
    (gap : Y+cut r.p+cut r.q ≤ J) :
    (price J Y step r:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ u ∈ FineD9.ledgerPairs 190 1957 955 with FineD9.primePairBit u=(r.p,r.q),
        SieveMass.pairRefundMass n A J Y u := by
  obtain ⟨pmin,pmax,pq,qfit,big,live,lev,efit,err,cost,profiles⟩ := checked
  have relative := AdaptivePairError.lower_harmonic root r.penalty16 pmin pmax live
  rw [← err] at relative
  have bracket := AdaptivePairError.brackets root r.penalty16 pmin pmax
  have level : r.level ≤ 4*(r.level/4) := by omega
  have counts (k : ℕ) (hk : k ∈ Icc 1 15) :
      ((bin (AdaptiveReplay.rows (orders r.penalty16) (cut r.p) false r.level) (r.level/4-k)).card:ℝ)
        ≤ value (profile r k).2*(2:ℝ)^(r.level/4-k:ℕ) := by
    have i := mem_Icc.mp hk
    let index : Fin 15 := ⟨k-1,by omega⟩
    have e : index.val+1 = k := by dsimp [index]; omega
    have valid := profiles index
    rw [e] at valid
    have count := AdaptivePairSupportReadout.count (c:=candidate r) (B:=r.level/4) root pmin pmax live
      (by omega) (by omega) level valid
    simpa only [candidate,Nat.cast_pow,Nat.cast_ofNat] using count
  apply AdaptivePairSliceLedger.word_sound_of_row theta root strong pmin pq qfit gap efit bracket relative
  intro P Q left right
  exact spatial_bound_of_counts theta hn hA height pmin pq
    (by omega) lev bracket left right (fun k => (profile r k).2) counts cost

theorem price_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A a J Y step : ℕ} (ha : 1956 ≤ a) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (r : Choice) (checked : Checked a r)
    (gap : Y+cut r.p+cut r.q ≤ J) :
    (price J Y step r:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ u ∈ FineD9.ledgerPairs 190 1957 955 with FineD9.primePairBit u=(r.p,r.q),
        SieveMass.pairRefundMass n A J Y u := by
  have old : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans height
  exact price_sound_at theta root strong (AdaptiveFirstLedger.enough_height old) height hA r checked gap

def priceWith (replacements : ℕ → Option Choice) (a J Y step i : ℕ) : ℕ :=
  match replacements i with
  | some row => price J Y step row
  | none => AdaptivePairSliceLedger.price a J Y step i

theorem priceWith_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A a J Y step i : ℕ} (ha : 1956 ≤ a) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) (gap : Y+700 ≤ J)
    (replacements : ℕ → Option Choice)
    (checked : ∀ row, replacements i = some row →
      Checked a row ∧ (row.p,row.q) = ((AdaptivePairCandidates.entry i).p,(AdaptivePairCandidates.entry i).q)) :
    (priceWith replacements a J Y step i:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ u ∈ FineD9.ledgerPairs 190 1957 955 with
        FineD9.primePairBit u=((AdaptivePairCandidates.entry i).p,(AdaptivePairCandidates.entry i).q),
        SieveMass.pairRefundMass n A J Y u := by
  cases result : replacements i with
  | none =>
    simpa only [priceWith,result] using
      AdaptivePairSliceLedger.price_sound (step:=step) theta root strong ha height hA fit gap
  | some row =>
    obtain ⟨valid, same⟩ := checked row result
    obtain ⟨_,pmax,_,qmax,_,_,_,_,_⟩ := AdaptivePairCandidates.all_checked fit
    have pEq := congrArg Prod.fst same
    have qEq := congrArg Prod.snd same
    have gap' : Y+cut row.p+cut row.q ≤ J := by
      change row.p = _ at pEq
      change row.q = _ at qEq
      unfold cut
      omega
    simpa only [priceWith,result,same] using price_sound (step:=step) theta root strong ha height hA row valid gap'

#print axioms priceWith_sound

end OppermannP2.AdaptivePairRepriced
