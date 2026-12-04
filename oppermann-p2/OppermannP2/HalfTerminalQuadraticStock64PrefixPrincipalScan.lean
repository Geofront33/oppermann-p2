import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalChoice
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalRuns

/-! Sum the two principal coefficients over all 99 rows in the same scan. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open Rebate800RightEndpoints (Endpoint)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 700000

/-- The fixed bias makes both signed columns nonnegative during packed accumulation. -/
def principalBias : ℕ := 2^80

private def signedCoeff (hard : Bool) (k : ℕ) (p : Endpoint) : ℤ :=
  if hard then p.hard else p.mark+((p.address:ℤ)-33137-k)*p.hard

private def coeff (hard : Bool) (k : ℕ) (p : Endpoint) : ℕ :=
  (signedCoeff hard k p+principalBias).toNat

def principalScore (j : ℕ) : ℕ := prefixPrincipalScore principalChoice j

private theorem score_bounds {j : ℕ} (used : j < prefixPrincipalCount) :
    1600 ≤ principalScore j ∧ principalScore j < 5633 :=
  prefixPrincipalScore_bounds principalChoice_valid used

private theorem signedCoeff_bounds (hard : Bool) (i : Fin 99) {k : ℕ} (fits : k < 5633) :
    |signedCoeff hard k (prefixPoint i k)| ≤ (principalBias:ℤ) := by
  obtain ⟨H,M,A⟩ := prefixPoint_bounds i k
  cases hard
  · have offset : |(((prefixPoint i k).address:ℤ)-33137-k)| ≤ (2^16:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    have prod := mul_le_mul offset H (abs_nonneg _) (by norm_num : (0:ℤ)≤2^16)
    simp only [signedCoeff, Bool.false_eq_true, ite_false]
    calc
      _ ≤ |(prefixPoint i k).mark| + |(((prefixPoint i k).address:ℤ)-33137-k)*(prefixPoint i k).hard| := abs_add_le ..
      _ ≤ 2^63+2^16*2^63 := by rw [abs_mul]; exact add_le_add M prod
      _ ≤ _ := by norm_num [principalBias]
  · exact H.trans (by norm_num [principalBias])

private theorem coeff_cast (hard : Bool) (i : Fin 99) {k : ℕ} (fits : k < 5633) :
    (coeff hard k (prefixPoint i k):ℤ) = signedCoeff hard k (prefixPoint i k)+principalBias := by
  have lower := (abs_le.mp (signedCoeff_bounds hard i fits)).1
  exact Int.toNat_of_nonneg (by omega)

private theorem coeff_le (hard : Bool) (i : Fin 99) {k : ℕ} (fits : k < 5633) :
    coeff hard k (prefixPoint i k) ≤ 2^81 := by
  have top := (abs_le.mp (signedCoeff_bounds hard i fits)).2
  have casted := coeff_cast hard i fits
  norm_num [principalBias] at top casted
  omega

private def packedScore (hard : Bool) (j : ℕ) : ℕ :=
  let k := principalScore j
  prefixPrincipalWeight j * prefixPack k (coeff hard k)

def scanPrincipal (hard : Bool) (first : ℕ) : ℕ → ℕ
  | 0 => 0
  | count+1 => packedScore hard first + scanPrincipal hard (first+1) count

theorem scanPrincipal_append (hard : Bool) (first a b : ℕ) :
    scanPrincipal hard first (a+b) = scanPrincipal hard first a+scanPrincipal hard (first+a) b := by
  induction a generalizing first with
  | zero => simp [scanPrincipal]
  | succ a ih =>
    rw [Nat.succ_add, scanPrincipal, scanPrincipal, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 a]

private def weighted (hard : Bool) (i : Fin 99) (j : ℕ) : ℕ :=
  prefixPrincipalWeight j * coeff hard (principalScore j) (prefixPoint i (principalScore j))

private theorem scanPrincipal_eq (hard : Bool) (first count : ℕ) (fits : first+count ≤ prefixPrincipalCount) :
    scanPrincipal hard first count = PackedPrincipal.pack 99 (fun i =>
      ∑ j ∈ range count, weighted hard (Fin.ofNat 99 i) (first+j)) := by
  induction count generalizing first with
  | zero => simp [scanPrincipal, PackedPrincipal.pack]
  | succ count ih =>
    obtain ⟨lower, upper⟩ := score_bounds (j:=first) (by omega)
    rw [scanPrincipal, packedScore, prefixPack_eq _ _ lower upper, ih _ (by omega),
      ← PackedPrincipal.pack_scale, ← PackedPrincipal.pack_add]
    congr 1
    ext i
    have reordered (j : ℕ) : first+1+j = first+j+1 := Nat.add_right_comm first 1 j
    simp only [Finset.sum_range_succ', Nat.add_zero, ← Nat.add_assoc, weighted, reordered]
    exact Nat.add_comm _ _

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
