import OppermannP2.D9PairBoxes
import OppermannP2.D9Margin

namespace OppermannP2.FineD9

open Finset LegendreP2 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)

private def pairBitCap (J Y : ℕ) : ℕ := (J-Y)/4+1

/-- A common finite domain for the prime pairs eligible to earn a refund. -/
noncomputable def ledgerPairs (z J Y : ℕ) : Finset (ℕ×ℕ) := by
  classical
  let P := Nat.primesBelow (2^pairBitCap J Y)
  exact (P ×ˢ P).filter (fun r => r.1 < r.2 ∧ boundary z ≤ (r.1 : ℝ))

def ledgerBits (J Y : ℕ) : Finset (ℕ×ℕ) :=
  range (pairBitCap J Y) ×ˢ range (pairBitCap J Y)

/-- For each binary box take the greatest of the three integer estimates. -/
def pairLedgerWord (width offset z J Y top : ℕ) (t : ℕ → Table) (analytic : (ℕ×ℕ) → ℕ) : ℕ :=
  ∑ bit ∈ ledgerBits J Y, max (max (quarterBitWord width offset z J Y top bit t)
    (physicalBitWord width offset z J Y top bit t)) (analytic bit)

private theorem boundary_le_pair_cap {J Y s : ℕ} (hs : s ≤ 4*(J-Y)) :
    FinePrimeMass.boundary s ≤ (2 : ℝ)^(pairBitCap J Y : ℕ) := by
  rw [FinePrimeMass.boundary, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have natural : s ≤ 16*pairBitCap J Y := by
    unfold pairBitCap
    omega
  have real : (s:ℝ) ≤ 16*(pairBitCap J Y:ℝ) := by exact_mod_cast natural
  linarith only [real]

private theorem rangePairs_subset_ledger {d z J Y a b : ℕ} (hz : 160 ≤ z)
    (lo : 4*z ≤ a) (order : a ≤ b) (fit : (a+d)+(b+d) ≤ 4*(J-Y)) :
    rangePairs d a b ⊆ ledgerPairs z J Y := by
  classical
  intro r hr
  obtain ⟨prod, ord⟩ := mem_filter.mp hr
  obtain ⟨left,right⟩ := mem_product.mp prod
  obtain ⟨p, lp, up⟩ := (FinePrimeMass.mem_block (by omega : 16 < a) (Nat.le_add_right a d)).mp left
  obtain ⟨q, _, uq⟩ := (FinePrimeMass.mem_block (by omega : 16 < b) (Nat.le_add_right b d)).mp right
  have pCap : r.1 < (2:ℕ)^pairBitCap J Y := by
    exact_mod_cast up.trans_le (boundary_le_pair_cap (by omega : a+d ≤ 4*(J-Y)))
  have qCap : r.2 < (2:ℕ)^pairBitCap J Y := by
    exact_mod_cast uq.trans_le (boundary_le_pair_cap (by omega : b+d ≤ 4*(J-Y)))
  have lower : boundary z ≤ (r.1:ℝ) := by
    rw [← boundary_quarter]
    exact (boundary_mono lo).trans lp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨pCap,p⟩,
    Nat.mem_primesBelow.mpr ⟨qCap,q⟩⟩, ord, lower⟩

/-- Compare the three ledgers against a shared set of prime pairs. The
declared physical tiles themselves prove their coverage by that set. -/
theorem pairLedgerWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ left) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (t : ℕ → Table)
    (table : ∀ bit ∈ ledgerBits J Y, ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (quarterTable : ∀ bit ∈ ledgerBits J Y, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (analytic : (ℕ×ℕ) → ℕ)
    (analyticSound : ∀ bit ∈ ledgerBits J Y, (analytic bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ r ∈ ledgerPairs z J Y with primePairBit r = bit,
        SieveMass.pairRefundMass n left J Y r) :
    (pairLedgerWord width offset z J Y top t analytic : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund J Y m := by
  classical
  have inside (r : ℕ×ℕ) (hr : r ∈ ledgerPairs z J Y) : primePairBit r ∈ ledgerBits J Y := by
    obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp hr).1
    obtain ⟨hp, primeP⟩ := Nat.mem_primesBelow.mp p
    obtain ⟨hq, primeQ⟩ := Nat.mem_primesBelow.mp q
    exact mem_product.mpr ⟨mem_range.mpr (Nat.log_lt_of_lt_pow primeP.ne_zero hp),
      mem_range.mpr (Nat.log_lt_of_lt_pow primeQ.ne_zero hq)⟩
  have good (r : ℕ×ℕ) (hr : r ∈ ledgerPairs z J Y) :
      r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ boundary z ≤ (r.1:ℝ) := by
    obtain ⟨prod, less, lower⟩ := mem_filter.mp hr
    obtain ⟨p,q⟩ := mem_product.mp prod
    exact ⟨(Nat.mem_primesBelow.mp p).2, (Nat.mem_primesBelow.mp q).2, less, lower⟩
  have fineIncluded (bit : ℕ×ℕ) (i : ℕ×ℕ) (hi : i ∈ physicalBitTiles width offset z J Y top bit) :
      pairs i.1 i.2 ⊆ ledgerPairs z J Y := by
    obtain ⟨prod, ord, _, fit⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact rangePairs_subset_ledger hz (mem_Ico.mp (mem_product.mp prod).1).1 ord fit.le
  have quarterIncluded (bit : ℕ×ℕ) (i : ℕ×ℕ) (hi : i ∈ quarterBitTiles width offset z J Y top bit) :
      quarterPairs i.1 i.2 ⊆ ledgerPairs z J Y := by
    obtain ⟨prod, ord, _, fit⟩ := mem_filter.mp hi
    have lo := (mem_Ico.mp (mem_product.mp prod).1).1
    exact rangePairs_subset_ledger hz (by omega) (by omega) (by omega)
  exact pairBoxMax_sound_of_ratio theta ratio hn ha hz ypos jy (ledgerBits J Y) (ledgerPairs z J Y) t inside good
    table (fun bit _ => fineIncluded bit) quarterTable (fun bit _ => quarterIncluded bit) analytic analyticSound

theorem pairLedgerWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ left) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (t : ℕ → Table)
    (table : ∀ bit ∈ ledgerBits J Y, ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (quarterTable : ∀ bit ∈ ledgerBits J Y, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (analytic : (ℕ×ℕ) → ℕ)
    (analyticSound : ∀ bit ∈ ledgerBits J Y, (analytic bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ r ∈ ledgerPairs z J Y with primePairBit r = bit,
        SieveMass.pairRefundMass n left J Y r) :
    (pairLedgerWord width offset z J Y top t analytic : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund J Y m :=
  pairLedgerWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn ha hz ypos jy t table quarterTable analytic analyticSound

/-- A complete integer margin with the certified cofactor rows and both
analytic ledgers gives the two half-interval witnesses in a score cell. -/
theorem holdsAt_of_ledger_margin_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n a z Y width offset roughAddress top : ℕ}
    (hn : 1999 ≤ n) (hz : 160 ≤ z) (hzy : z < Y) (topGe : z ≤ top)
    (heightLo : 2^a ≤ (n^2+2*n)^4) (heightHi : (n^2+2*n)^4 < 2^(a+1))
    (low : 2*Y ≤ a+1) (high : a+1 < 3*Y) (compat : a+1 ≤ z+2*Y)
    (addr : offset ≤ roughAddress) (baseLive : roughAddress < width) (markLive : offset+4*Y < width)
    (t : ℕ → Table) (marked : ℕ → ℕ) (refunded : (ℕ×ℕ) → ℕ)
    (table : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ q ∈ Icc z top,
      Bounds offset n left width (quarterPrefix q) (t q))
    (markBound : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ i ∈ Icc (z/4) ((Y-1)/4),
      (scale : ℝ)*∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y:ℝ)-score p) * SieveMass.cofactorMass n left p (boundary z) ≤
      (marked i : ℝ)*Y*halfTableVolume n z)
    (refundBound : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ bit ∈ ledgerBits (a+1) Y,
      (refunded bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ r ∈ ledgerPairs z (a+1) Y with primePairBit r = bit,
        SieveMass.pairRefundMass n left (a+1 : ℕ) Y r)
    (margin : (0 : ℤ) < ((scale-t z false roughAddress : ℕ)*initialWord (a+1) Y/scale : ℕ) -
      (∑ i ∈ Icc (z/4) ((Y-1)/4), min (marked i) (markedBitWords (t z) offset z Y i) : ℕ) -
      dyadicSquareDebit a z scale + pairLedgerWord width offset z (a+1) Y top t refunded) : HoldsAt n := by
  refine holdsAt_of_margin theta hn hz hzy heightLo heightHi low high compat addr baseLive markLive marked
    (fun l hl => table l hl z (mem_Icc.mpr ⟨le_rfl,topGe⟩)) markBound ?_ margin
  intro l hl
  have positive : 1 ≤ l := by
    have nPos : 0 < n := by omega
    have lPos : 0 < l := by
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> positivity
    exact lPos
  apply pairLedgerWord_sound_of_ratio theta ratio (by omega) positive hz (by omega) (by omega) t
    (analytic := refunded) _ _ (refundBound l hl)
  · intro bit _ i hi
    have prod := (mem_filter.mp (mem_filter.mp hi).1).1
    have ⟨lo,up⟩ := mem_Ico.mp (mem_product.mp prod).1
    apply table l hl _ (mem_Icc.mpr ?_)
    unfold pairCutoff rangePairCutoff
    omega
  · intro bit _ i hi
    have prod := (mem_filter.mp hi).1
    have ⟨lo,up⟩ := mem_Ico.mp (mem_product.mp prod).1
    exact table l hl _ (mem_Icc.mpr (by omega))

theorem holdsAt_of_ledger_margin (theta : Theta4) (root : ThetaRoot)
    {n a z Y width offset roughAddress top : ℕ}
    (hn : 1999 ≤ n) (hz : 160 ≤ z) (hzy : z < Y) (topGe : z ≤ top)
    (heightLo : 2^a ≤ (n^2+2*n)^4) (heightHi : (n^2+2*n)^4 < 2^(a+1))
    (low : 2*Y ≤ a+1) (high : a+1 < 3*Y) (compat : a+1 ≤ z+2*Y)
    (addr : offset ≤ roughAddress) (baseLive : roughAddress < width) (markLive : offset+4*Y < width)
    (t : ℕ → Table) (marked : ℕ → ℕ) (refunded : (ℕ×ℕ) → ℕ)
    (table : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ q ∈ Icc z top,
      Bounds offset n left width (quarterPrefix q) (t q))
    (markBound : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ i ∈ Icc (z/4) ((Y-1)/4),
      (scale : ℝ)*∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y:ℝ)-score p) * SieveMass.cofactorMass n left p (boundary z) ≤
      (marked i : ℝ)*Y*halfTableVolume n z)
    (refundBound : ∀ left ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ bit ∈ ledgerBits (a+1) Y,
      (refunded bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ r ∈ ledgerPairs z (a+1) Y with primePairBit r = bit,
        SieveMass.pairRefundMass n left (a+1 : ℕ) Y r)
    (margin : (0 : ℤ) < ((scale-t z false roughAddress : ℕ)*initialWord (a+1) Y/scale : ℕ) -
      (∑ i ∈ Icc (z/4) ((Y-1)/4), min (marked i) (markedBitWords (t z) offset z Y i) : ℕ) -
      dyadicSquareDebit a z scale + pairLedgerWord width offset z (a+1) Y top t refunded) : HoldsAt n :=
  holdsAt_of_ledger_margin_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz hzy topGe heightLo heightHi low high compat addr baseLive markLive
    t marked refunded table markBound refundBound margin

end OppermannP2.FineD9
