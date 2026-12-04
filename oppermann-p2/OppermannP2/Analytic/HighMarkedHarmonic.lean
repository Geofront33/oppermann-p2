import OppermannP2.Analytic.HighMarkedRosser
import OppermannP2.Analytic.TailA8Upstream
import OppermannP2.DyadicBandNoPairs
import LegendreP2.ScoredModel.Prefix1280
import LegendreP2.ScoredModel.Block1280

/-! The verified Rosser checkpoint at score 1440 bounds the true model
at the high pilot cutoff 1436. This avoids replaying the original score-1436 state. -/

namespace OppermannP2.HighMarkedHarmonic

open Finset LegendreP2 DyadicPrimeMass BrunBudget
open Rosser.Groups (frac)
open Rosser.Groups.VectorWords (Words)
open ScoredSieve (atThreshold relative)
open ScoredSieve.Model (run levels state)
open DyadicRosserSchedule (schedule)
open Rosser.Groups (maskedSteps)
open private DyadicRosserSchedule.masked_score from LegendreP2.DyadicRosserSchedule
open HalfTable (quarterPrefix halfTableVolume)
open HighMarkedRosser (steps weight reciprocal upperModuli harmonicWord)
open private FineD9.sum_over_quarters from OppermannP2.FineD9

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

/- This is the endpoint of the already checked 1280→1440 subchain. -/
open Lean Elab Term in
elab "highState%" : term => do
  let e ← getConstInfo ``LegendreP2.ScoredSieve.Model.Block1280.at1440
  pure e.type.bindingBody!.appArg!.appArg!

private def checkpointState : Words := highState%

theorem checkpoint : run 1440 = some checkpointState :=
  ScoredSieve.Model.Block1280.at1440 ScoredSieve.Model.at1280

/- Byte data are the little-endian unsigned level choices extracted
from the journal archive's dyadic/choices/3555.levels. -/
open Lean Elab Term in
elab "highMarkLevels%" : term => do
  let bytes ← IO.FS.readBinFile "data/high-3555.levels"
  unless bytes.size = 2772 do throwError "expected exactly 1386 marked levels"
  let values := Array.ofFn fun k : Fin 1386 =>
    bytes[2*k.val]!.toNat + 256*bytes[2*k.val+1]!.toNat
  return toExpr values

def choices : Array ℕ := highMarkLevels%

def level (i : ℕ) : ℕ := choices[i-359]?.getD 0

def errorWord (i : ℕ) : ℕ := ceilDiv (checkpointState.cell levels true (level i)) 32

def mainWord (i : ℕ) : ℕ := harmonicWord 7062 (16*i) (16*(i+1)) (errorWord i)

theorem first_main : mainWord 359 = 19662381695 := by decide +kernel

theorem first_level : level 359 = 6284 := by decide +kernel

private theorem levels_fit : choices.toList.all (fun j => decide (j < levels)) = true := by
  decide +kernel

private theorem fit (i : ℕ) : level i < levels := by
  unfold level
  cases found : choices[i-359]? with
  | none => simp [levels]
  | some j =>
    have mem : j ∈ choices.toList := by
      have h : choices.toList[i-359]? = some j := by simpa only [Array.getElem?_toList] using found
      exact List.mem_of_getElem? h
    exact of_decide_eq_true (List.all_eq_true.mp levels_fit j mem)

private theorem quarter_pow (Z : ℕ) : boundary Z ^ 4 = (2:ℝ)^Z := by
  unfold boundary
  rw [← Real.rpow_mul_natCast (by norm_num)]
  rw [show (Z:ℝ)/4*(4:ℕ)=(Z:ℕ) by norm_num,Real.rpow_natCast]

/-- Overextending the checked enclosing score cannot change the actual
Rosser schedule once the strict real cutoff is imposed. This is an
equality of the ordered lists of sieve steps. -/
theorem threshold_stable {v Z : ℕ} (h : Z ≤ v) :
    atThreshold v (boundary Z) = steps Z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold atThreshold at ih ⊢
    rw [Nat.add_succ,schedule,List.filter_append,ih]
    have none :
        (maskedSteps (Z+k+1) (ScoredSieve.noClip (Z+k+1)) (DyadicRosserSchedule.primes (Z+k+1))).filter
            (fun s => decide ((s.prime:ℝ)<boundary Z)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s h
      have fresh := DyadicRosserSchedule.masked_score h
      have hs : s ∈ schedule ScoredSieve.noClip (Z+k+1) := List.mem_append_left _ h
      have data := DyadicRosserSchedule.label hs
      intro hd
      have low := of_decide_eq_true hd
      have pp : (s.prime:ℝ)^4 ≤ (2:ℝ)^Z := by
        rw [← quarter_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) low.le 4
      have pn : s.prime^4 ≤ (2:ℕ)^Z := by exact_mod_cast pp
      have cut := (DyadicRosserSchedule.score_iff data.1.pos).mpr pn
      omega
    rw [none,List.nil_append]

private theorem round_relative (e : ℕ) : frac e ≤ value (ceilDiv e 32) := by
  have natural : e ≤ 32*ceilDiv e 32 := by
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < (32:ℕ))).mp (le_refl (e ⌈/⌉ 32))
  have real : (e:ℝ) ≤ 32*((ceilDiv e 32:ℕ):ℝ) := by exact_mod_cast natural
  unfold frac value Rosser.Groups.Q
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have scal : (2:ℝ)^48 = 32*(unit:ℝ) := by norm_num
  change (e:ℝ)/((2:ℝ)^48) ≤ _
  rw [scal]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right real (Nat.cast_nonneg (α := ℝ) unit)]

private theorem reciprocal_of_checked (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {v Z : ℕ} (vmax : v ≤ 8192) (small : Z ≤ v)
    {snapshot : Words} (done_ : run v = some snapshot) {j : ℕ} (hj : j < levels) :
    reciprocal Z j ≤ BlockSieve.V (quarterPrefix Z)*
      (1+value (ceilDiv (snapshot.cell levels true j) 32)) := by
  have raw := TailA8Sound.physical (TailA8Upstream.butheA8_of_thetaRoot root) theta done_
    vmax (v := v) le_rfl hj true (boundary Z)
  have state_eq : state v = snapshot := by rw [state,done_]; rfl
  rw [threshold_stable small, state_eq] at raw
  have hd := TailA8Upstream.threshold_density (Z := Z) (z := boundary Z) (quarter_pow Z).le
  change Rosser.density ScoredSieve.mass (steps Z) = BlockSieve.V (quarterPrefix Z) at hd
  have pos : 0 < BlockSieve.V (quarterPrefix Z) :=
    BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)
  have est := raw.trans (round_relative _)
  simp only [relative,Rosser.Groups.error,Rosser.Groups.dir,Rosser.Groups.read,ite_true,one_mul,Rosser.Groups.model] at est
  rw [hd] at est
  change (reciprocal Z j - BlockSieve.V (quarterPrefix Z)) /
    BlockSieve.V (quarterPrefix Z) ≤ value (ceilDiv (snapshot.cell levels true j) 32) at est
  have scaled := (div_le_iff₀ pos).mp est
  rw [mul_add,mul_one]
  linarith only [scaled]

/-- The rounded high-pilot harmonic coefficient is an upper bound on
the true Rosser reciprocal sum of the same selected modulus support. -/
theorem reciprocal_bound (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) (i : ℕ) :
    reciprocal 1436 (level i) ≤ BlockSieve.V (quarterPrefix 1436)*(1+value (errorWord i)) :=
  reciprocal_of_checked theta root (by decide : 1440 ≤ 8192) (by decide : 1436 ≤ 1440) checkpoint (fit i)

/-- One chosen row combines the checked harmonic word with a spatial
price for the very same Rosser level. -/
theorem one_mark (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A i spatial : ℕ} (hi : i ∈ Ico 359 1745)
    (rect : |halfTentRectangle n A (upperModuli 1436 (level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) BrunMarkedAdapter.sieveSign (weight 7062)|
      ≤ value spatial * halfTableVolume n 1436) :
    (unit:ℝ)*(∑ p ∈ FinePrimeMass.block (16*i) (16*(i+1)), max 0 ((7062:ℝ)-SievePointwise.score p)*
      SieveMass.cofactorMass n A p (boundary 1436)) ≤
      ((mainWord i+spatial:ℕ):ℝ)*7062*halfTableVolume n 1436 := by
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  exact HighMarkedRosser.block_of_words theta (by omega) (by omega) (by omega)
    (by change 16*(i+1) ≤ 4*7062; omega)
    (reciprocal_bound theta root i) rect

/-- The complete harmonic ledger, summed over the 1386 actual prime
bits, with their spatial words as inputs. -/
theorem analytic_marks_of_spatial (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (spatial : ℕ → ℕ)
    (rect : ∀ i ∈ Ico 359 1745, |halfTentRectangle n A (upperModuli 1436 (level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) BrunMarkedAdapter.sieveSign (weight 7062)|
      ≤ value (spatial i)*halfTableVolume n 1436) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((∑ i ∈ Ico 359 1745, (mainWord i+spatial i):ℕ):ℝ)*7062*halfTableVolume n 1436 := by
  let f := fun p => max 0 ((7062:ℝ)-SievePointwise.score p)*
    SieveMass.cofactorMass n A p (boundary 1436)
  change (unit:ℝ)*(∑ p ∈ FinePrimeMass.block (16*359) (16*1745), f p) ≤ _
  have split :
      (∑ p ∈ FinePrimeMass.block (16*359) (16*1745), f p) =
      ∑ i ∈ Ico 359 1745, ∑ p ∈ FinePrimeMass.block (16*i) (16*(i+1)), f p := by
    rw [FineD9.sum_over_bins _ _ (show 16*359 ≤ 16*1745 by decide)]
    have group : ∀ a ∈ Ico (16*359) (16*1745), a/16 ∈ Ico 359 1745 := by
      intro a ha
      have ⟨l,h⟩ := mem_Ico.mp ha
      exact mem_Ico.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to group]
    apply sum_congr rfl
    intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    rw [FineD9.sum_over_bins (16*i) _ (by omega)]
    have fibers : ((Ico (16*359) (16*1745)).filter (fun a => a/16=i)) = Ico (16*i) (16*(i+1)) := by
      ext a
      simp only [mem_filter,mem_Ico]
      omega
    rw [fibers]
  rw [split, mul_sum, Nat.cast_sum, sum_mul, sum_mul]
  exact sum_le_sum (fun i hi => one_mark theta root hi (rect i hi))

end OppermannP2.HighMarkedHarmonic
