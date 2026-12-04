import OppermannP2.Analytic.D9UnitPairsEarly
import OppermannP2.Analytic.D9TerminalMixedRefund

/-! Unit-score physical cells outside a low off-diagonal analytic region. -/

namespace OppermannP2.D9Terminal.UnitComplement

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale halfTableVolume Table)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.D9UnitBankEarly (bank bank_sound read_correct)
open private unitBox_valid unitBox_apart unitBox_injective from OppermannP2.Analytic.D9UnitPairRefund
open private block_log from OppermannP2.D9PairBoxes
open private halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option maxRecDepth 20000

def keep (z bitCut i j : ℕ) : Prop :=
  bitCut≤(z+i)/4 ∨ (z+i)/4=(z+i+j)/4

instance (z bitCut i j : ℕ) : Decidable (keep z bitCut i j) := by
  unfold keep
  infer_instance

def selected (z bitCut a J Y rows cols : ℕ) : Finset QuarterRectangle :=
  ((range rows ×ˢ range cols).filter (fun ij => knownUnitBox a z J Y ij ∧ keep z bitCut ij.1 ij.2)).image
    (fun ij => unitBox z ij.1 ij.2)

noncomputable def pairSet (z bitCut a J Y rows cols : ℕ) : Finset (ℕ×ℕ) :=
  (selected z bitCut a J Y rows cols).biUnion QuarterRectangle.primes

private theorem selected_read {z bitCut a J Y rows cols : ℕ} {b : QuarterRectangle}
    (hb : b∈selected z bitCut a J Y rows cols) :
    ∃ i<rows, ∃ j, j<cols ∧ knownUnitBox a z J Y (i,j) ∧ keep z bitCut i j ∧ b=unitBox z i j := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hb
  obtain ⟨bounds,room,accept⟩ := mem_filter.mp hij
  obtain ⟨ir,jr⟩ := mem_product.mp bounds
  exact ⟨i,mem_range.mp ir,j,mem_range.mp jr,room,accept,rfl⟩

def rowCredit (z bitCut a J Y cols i : ℕ) : ℕ :=
  ((List.range cols).map fun j =>
    if knownUnitBox a z J Y (i,j) ∧ keep z bitCut i j then
      let b := unitBox z i j
      b.credit (HalfTable.Packed.D9UnitBankEarly.read b.leftEnd) (scoreOffset a) z J Y
    else 0).sum

theorem pairSet_good {z bitCut a J Y rows cols : ℕ} (hz : 160≤z) {r : ℕ×ℕ}
    (hr : r∈pairSet z bitCut a J Y rows cols) : RefundPair z r := by
  obtain ⟨b,hb,inside⟩ := mem_biUnion.mp hr
  obtain ⟨i,_,j,_,_,_,rfl⟩ := selected_read hb
  exact QuarterRectangle.prime_order hz (unitBox_valid z i j) inside

theorem pairSet_bits {z bitCut a J Y rows cols : ℕ} (hz : 160≤z) {r : ℕ×ℕ}
    (hr : r∈pairSet z bitCut a J Y rows cols) :
    bitCut≤(primePairBit r).1 ∨ (primePairBit r).1=(primePairBit r).2 := by
  obtain ⟨b,hb,inside⟩ := mem_biUnion.mp hr
  obtain ⟨i,_,j,_,_,accept,rfl⟩ := selected_read hb
  obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp inside).1
  have left := block_log (by omega : 16<4*(z+i)) (by omega : 4*(z+i)≤4*(z+i+1)) (by omega) p
  have right := block_log (by omega : 16<4*(z+i+j)) (by omega : 4*(z+i+j)≤4*(z+i+j+1)) (by omega) q
  unfold keep at accept
  unfold primePairBit
  omega

theorem pairMass_from_read {n A z bitCut a J Y rows cols G : ℕ} (hn : 2^48≤n)
    (height : 2^a≤((n+1)^2-1)^4) (low : 232≤z) (last : a≤2604) (fit : z+rows≤384)
    (yp : 0<Y) (jy : Y≤J) (quoted : G≤∑ i∈range rows,rowCredit z bitCut a J Y cols i) :
    (G:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*∑ r∈pairSet z bitCut a J Y rows cols,
      SieveMass.pairRefundMass n A J Y r := by
  let tiles := selected z bitCut a J Y rows cols
  let table := HalfTable.Packed.D9UnitBankEarly.read
  have price : (∑ b∈tiles,b.credit (table b.leftEnd) (scoreOffset a) z J Y) =
      ∑ i∈range rows,rowCredit z bitCut a J Y cols i := by
    unfold tiles selected
    rw [Finset.sum_image (fun _ _ _ _ h => unitBox_injective z h),sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    unfold rowCredit
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  have audit (b : QuarterRectangle) (hb : b∈tiles) :
      (b.credit (table b.leftEnd) (scoreOffset a) z J Y:ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈b.primes,SieveMass.pairRefundMass n A J Y r := by
    obtain ⟨i,hi,j,_,room,_,rfl⟩ := selected_read hb
    let b := unitBox z i j
    have addr : rectanglePairAddress (4*(b.leftEnd-b.leftStart)) (4*(b.rightEnd-b.rightStart))
        (scoreOffset a) (4*b.leftStart) (4*b.rightStart)=b.address (scoreOffset a) := by
      unfold rectanglePairAddress QuarterRectangle.address b unitBox
      dsimp only
      omega
    have room' : b.address (scoreOffset a) < 28913 := room.1
    have cut_eq : b.leftEnd=z+i+1 := rfl
    have cut_lo : 233≤b.leftEnd := by rw [cut_eq]; omega
    have cut_hi : b.leftEnd≤384 := by rw [cut_eq]; omega
    have read_live : 6302≤(b.address (scoreOffset a)+3)/4 := by
      unfold b QuarterRectangle.address unitBox scoreOffset
      dsimp only
      omega
    have eq : b.credit (table b.leftEnd) (scoreOffset a) z J Y =
        b.credit (expandQuarter (bank b.leftEnd)) (scoreOffset a) z J Y := by
      unfold QuarterRectangle.credit rectanglePairCreditWord table
      rw [addr,read_correct cut_lo cut_hi read_live]
    rw [eq]
    exact QuarterRectangle.credit_sound CompactThetaCount.theta4
      (SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh)
      ((by decide : 2≤2^48).trans hn) (by omega) (unitBox_valid z i j) yp jy room'
      (bank_sound cut_lo cut_hi hn (by omega) height)
  have disj : Set.PairwiseDisjoint (↑tiles : Set QuarterRectangle) QuarterRectangle.primes := by
    intro b hb c hc ne
    obtain ⟨i,_,j,_,_,_,rfl⟩ := selected_read hb
    obtain ⟨k,_,l,_,_,_,rfl⟩ := selected_read hc
    exact QuarterRectangle.disjoint (unitBox_apart z ne)
  have paid : ((∑ b∈tiles,b.credit (table b.leftEnd) (scoreOffset a) z J Y:ℕ):ℝ)*Y*halfTableVolume n z ≤
      (scale:ℝ)*∑ r∈pairSet z bitCut a J Y rows cols,SieveMass.pairRefundMass n A J Y r := by
    rw [Nat.cast_sum,sum_mul,sum_mul,mul_sum,pairSet,sum_biUnion disj]
    exact sum_le_sum (fun b hb => by simpa only [mul_sum] using audit b hb)
  rw [price] at paid
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr quoted)
    (Nat.cast_nonneg Y)) (halfTableVolume_nonneg n z)).trans paid

#print axioms pairSet_bits
#print axioms pairMass_from_read

end OppermannP2.D9Terminal.UnitComplement
