import OppermannP2.Analytic.D9TerminalPairs
import OppermannP2.Analytic.HighMarkedHarmonicNoPsi
import OppermannP2.HalfTableHighReadout
import OppermannP2.HalfTableQuarterStride

/-! Read the rough, high-marked, and harmonic terms of a terminal band. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 FineD9 SievePointwise
open DyadicPrimeMass (Theta4 boundary)
open HalfTable (scale roundProduct halfTableVolume)
open HalfTable.Packed (Rows expandQuarter lane)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)
open BrunBudget (unit value ceilDiv)
open HighMarkedRosser (harmonicWord upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open Rosser.Groups.VectorWords (Words)
open ScoredSieve.Model (levels)
open private HighMarkedHarmonicNoPsi.reciprocal_of_checked from OppermannP2.Analytic.HighMarkedHarmonicNoPsi

def roughRead (tail start h : ℕ) : ℕ :=
  scale-digit tail ((offset h+3)/4-start)

theorem rough_eq {words : Rows} {tail start h : ℕ} (known : drop (lane words false) start=tail)
    (live : start≤(offset h+3)/4) :
    scale-expandQuarter words false (offset h)=roughRead tail start h := by
  simp only [roughRead,←known,digit_drop,Nat.add_sub_of_le live,expandQuarter,HalfTable.Packed.read]

def topQuarter (tail start h Y q : ℕ) : ℕ :=
  roundProduct (FinePrimeMass.weightedUpper scale (4*q) (4*(q+1)) (4*Y))
    (scale+digit tail ((offset h+4*(q+1)+3)/4-start))

def topRead (tail start h Y split : ℕ) : ℕ :=
  ∑ q∈Ico (4*split) Y,topQuarter tail start h Y q

theorem top_le {words : Rows} {tail start h z Y split : ℕ} (known : drop (lane words true) start=tail)
    (live : start≤(offset h+4*(4*split+1)+3)/4) (zSplit : z≤4*split) :
    (∑ i∈Ico split ((Y-1)/4+1),markedBitWords (expandQuarter words) (offset h) z Y i) ≤
      topRead tail start h Y split := by
  have cell (i : ℕ) (hi : i∈Ico split ((Y-1)/4+1)) :
      markedBitWords (expandQuarter words) (offset h) z Y i ≤
      ∑ q∈Ico (max z (4*i)) (min Y (4*(i+1))),topQuarter tail start h Y q := by
    unfold markedBitWords
    apply sum_le_sum
    intro q hq
    have qMin : 4*split≤q := by
      have ib := (mem_Ico.mp hi).1
      have qb := (mem_Ico.mp hq).1.trans' (le_max_right z (4*i))
      omega
    have address : start≤(offset h+4*(q+1)+3)/4 := by omega
    have compare : markedRangeWord (expandQuarter words) (offset h) (4*q) (4*(q+1)) Y =
        topQuarter tail start h Y q := by
      simp only [markedRangeWord,topQuarter,←known,digit_drop,Nat.add_sub_of_le address,
        expandQuarter,HalfTable.Packed.read]
    rw [←compare]
    exact min_le_left _ _
  refine (sum_le_sum cell).trans_eq ?_
  unfold topRead
  have mapTo : ∀ q∈Ico (4*split) Y, q/4∈Ico split ((Y-1)/4+1) := by
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  rw [←sum_fiberwise_of_maps_to mapTo]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext q
  have lower := (mem_Ico.mp hi).1
  simp only [mem_filter,mem_Ico,max_le_iff,lt_min_iff]
  omega

def harmonicAt (snapshot : Words) (z Y level i : ℕ) : ℕ :=
  harmonicWord Y (markedBitLo z i) (markedBitHi Y i) (ceilDiv (snapshot.cell levels true level) 32)

theorem one_mark (theta : Theta4) {snapshot : Words} {n A z Y i level spatial : ℕ}
    (small : 160≤z) (large : z≤8192) (hz : z<Y)
    (hi : i∈Icc (z/4) ((Y-1)/4)) (levelFit : level<levels)
    (exactRun : TailA8Repriced.NoFinitePsi.run z=some snapshot)
    (rect : |halfTentRectangle n A (upperModuli z level)
        (FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i)) sieveSign (weight Y)| ≤
        value spatial*halfTableVolume n z) :
    (unit:ℝ)*∑ p∈FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
      max 0 ((Y:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary z) ≤
      ((harmonicAt snapshot z Y level i+spatial:ℕ):ℝ)*Y*halfTableVolume n z := by
  obtain ⟨imin,imax⟩ := mem_Icc.mp hi
  have order : markedBitLo z i < markedBitHi Y i := by unfold markedBitLo markedBitHi; omega
  have span : markedBitHi Y i ≤ markedBitLo z i+16 := by unfold markedBitLo markedBitHi; omega
  have logMin : 26 ≤ 69*markedBitLo z i/1600 := by unfold markedBitLo; omega
  have cap : markedBitHi Y i ≤ 4*Y := min_le_left _ _
  have recip := HighMarkedHarmonicNoPsi.reciprocal_of_checked TailPrimeInputsRH.rh theta
    (v:=z) (Z:=z) large le_rfl exactRun levelFit
  exact HighMarkedRosser.block_of_words theta order span logMin cap recip rect

#print axioms top_le
#print axioms one_mark

end OppermannP2.D9Terminal
