import NearMarkedBandEnergy1000
import D9SplitFold
import D9NonemptyIdentity1077

/-! Physical column facts before making any choice of scalar mesh. -/
namespace OppermannP2.NearMarkedTilePhysical

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (markChecked)
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSievePhysical (mem_markedPrimes)
open HeadTailPhysicalCuts (columnMode)
open ShiftedTailTransport (witnessedTailColsAt label)
open D9SplitFold (nonemptyColumns columns_witnessed columns_mark_cap)
open D9NonemptyIdentity1077 (modeColumns)
open NearActualPeelMass1000 (leading column_shape)
open private long_read_at from ShiftedTailTransport
open private mark_dvd quotient_squarefree from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

def columns (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  modeColumns n (nonemptyColumns n b terminal k) true

def quotientPosition (n m : ℕ) : ℝ := log ((m/mark n m : ℕ) : ℝ)/logReference n

def leadingPosition (n m : ℕ) : ℝ := log (leading (m/mark n m) : ℝ)/logReference n

theorem tagged {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell} (h : m ∈ columns n b terminal k) :
    mark n m ≠ 1 := by
  simpa [label,columnMode,markChecked] using (mem_filter.mp h).2

theorem witnessed {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell} (h : m ∈ columns n b terminal k) :
    m ∈ witnessedTailColsAt n b terminal k false :=
  columns_witnessed (mem_filter.mp h).1

theorem logarithms {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (actual : m ∈ columns n b terminal k) :
    let L := logReference n
    let t := log (mark n m : ℝ)
    let q := log ((m/mark n m : ℕ) : ℝ)
    let a := (k.1 : ℝ)*log 2
    0.124*L ≤ t ∧ t ≤ 0.4*L ∧ a ≤ q+t ∧ q+t ≤ a+log 2 := by
  intro L t q a
  have data := long_read_at large (mem_inter.mp (witnessed actual)).1
  have dv := mark_dvd n m data.1.2
  have sf := quotient_squarefree n m data.1.2
  have pr : 0 < ((m/mark n m : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have mp : 0 < (m : ℝ) := by exact_mod_cast data.1.1
  obtain ⟨prime,lo,_⟩ := mem_markedPrimes.mp
    ((mem_insert.mp data.2.1).resolve_left (tagged actual))
  have prod : (mark n m : ℝ)*((m/mark n m : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.mul_div_cancel' dv
  have logs : t+q = log (m : ℝ) := by
    unfold t q
    rw [← log_mul (Nat.cast_ne_zero.mpr prime.ne_zero) pr.ne',prod]
  have taglo : 0.124*L ≤ t := by
    norm_num only [L,t,show (0.124 : ℝ) = 31/250 by norm_num]
    simpa only [log_exp] using log_le_log (exp_pos _) lo
  obtain ⟨left,right⟩ := mem_Ico.mp data.2.2.1
  have logM : log ((2^k.1 : ℕ) : ℝ) = a := by
    push_cast
    exact log_pow _ _
  have mlo := log_le_log (by positivity : 0 < ((2^k.1 : ℕ) : ℝ))
    (show ((2^k.1 : ℕ) : ℝ) ≤ m by exact_mod_cast left)
  have mhi := log_le_log mp
    (show (m : ℝ) ≤ 2*((2^k.1 : ℕ) : ℝ) by exact_mod_cast right.le)
  rw [logM] at mlo
  rw [log_mul (by norm_num) (by positivity),logM] at mhi
  exact ⟨taglo,columns_mark_cap (mem_filter.mp actual).1,
    by linarith only [logs,mlo],by linarith only [logs,mhi]⟩

theorem leading_mem {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (actual : m ∈ columns n b terminal k) :
    leading (m/mark n m) ∈ (m/mark n m).primeFactors := by
  obtain ⟨_,word⟩ := column_shape large (witnessed actual)
  obtain ⟨prime,prod,_,sq,_⟩ := NearMarkedPeel1000.witnessed_peel large (witnessed actual) word
  apply Nat.mem_primeFactors.mpr
  exact ⟨prime, ⟨_,prod.symm⟩, by rw [←prod]; exact Nat.mul_ne_zero prime.ne_zero sq.ne_zero⟩

#print axioms logarithms
#print axioms leading_mem

end
end OppermannP2.NearMarkedTilePhysical
