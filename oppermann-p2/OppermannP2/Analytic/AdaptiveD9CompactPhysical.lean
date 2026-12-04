import OppermannP2.Analytic.AdaptiveD9IntegratedReciprocal
import OppermannP2.Analytic.AdaptiveD9VariablePhysical
import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! Sum physical D9 refunds with the checked compact reciprocal
lower words and a supplied D3 table at each used cutoff. -/

namespace OppermannP2.AdaptiveD9CompactPhysical

open Finset LegendreP2 FineD9 SievePointwise
open LegendreP2.DyadicPrimeMass (boundary)
open HalfTable (scale halfTableVolume Bounds Table quarterPrefix)
open AdaptiveD9IntegratedReciprocal (lowerWord lowerWord_sound)
open AdaptiveD9VariablePhysical (RefundBound)
open private bin_log from OppermannP2.D9PairBoxes
open private rangePairs_subset_ledger from OppermannP2.D9Ledger
open private volume_nonneg' from OppermannP2.FineD9Pairs

set_option Elab.async false
set_option exponentiation.threshold 10000

noncomputable section

private def tiles (K Z J Y : ℕ) (b : ℕ×ℕ) := localFineTiles K 0 Z J Y 252 b

private def fiber (Z J Y : ℕ) (b : ℕ×ℕ) :=
  (ledgerPairs Z J Y).filter fun r => primePairBit r = b

def boxWord (tables : ℕ → Table) (K Z J Y : ℕ) (b : ℕ×ℕ) : ℕ :=
  ∑ i ∈ tiles K Z J Y b,
    rectanglePairCreditAt (tables (pairCutoff i.1)) (pairCutoff i.1) 1 1 0 Z J Y i.1 i.2
      (lowerWord i.1) (lowerWord i.2)

/-- Read the same physical tiles from a later, better cofactor table. -/
theorem boxWord_mono {t u : ℕ → Table} {K K' Z J Y : ℕ} (room : K ≤ K') (b : ℕ×ℕ)
    (readouts : ∀ i ∈ tiles K Z J Y b,
      u (pairCutoff i.1) false (pairAddress 0 i.1 i.2) ≤ t (pairCutoff i.1) false (pairAddress 0 i.1 i.2)) :
    boxWord t K Z J Y b ≤ boxWord u K' Z J Y b := by
  have subset : tiles K Z J Y b ⊆ tiles K' Z J Y b := by
    intro i live
    unfold tiles localFineTiles at live ⊢
    obtain ⟨inside,ordered,address,active⟩ := mem_filter.mp live
    exact mem_filter.mpr ⟨inside,ordered,address.trans_le room,active⟩
  unfold boxWord
  calc
    _ ≤ ∑ i ∈ tiles K Z J Y b,
        rectanglePairCreditAt (u (pairCutoff i.1)) (pairCutoff i.1) 1 1 0 Z J Y i.1 i.2
          (lowerWord i.1) (lowerWord i.2) := by
      apply sum_le_sum
      intro i live
      have word := Nat.sub_le_sub_left (readouts i live) scale
      unfold rectanglePairCreditAt
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left _ word
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)

theorem boxWord_grows_from_initial (t : ℕ → Table) {K Z J₀ Y₀ J Y cap : ℕ} (b : ℕ×ℕ)
    (cp : 0 < cap) (yp : 0 < Y) (later : J₀-Y₀ ≤ J-Y)
    (fixed : tiles K Z J₀ Y₀ b=tiles K Z J Y b)
    (capGap : ∀ i∈tiles K Z J₀ Y₀ b, 4*(J₀-Y₀)-((i.1+1)+(i.2+1)) ≤ cap) :
    (1+(4*((J-Y)-(J₀-Y₀)):ℕ)/ (cap:ℝ))*((Y₀:ℝ)*boxWord t K Z J₀ Y₀ b) ≤
      (Y:ℝ)*boxWord t K Z J Y b+((tiles K Z J₀ Y₀ b).card:ℝ)*Y := by
  let diag (i : ℕ×ℕ) : ℕ := if i.1=i.2 then 2 else 1
  let D (i : ℕ×ℕ) := scale^2*pairCutoff i.1*(27^4+11)*4*diag i
  let density (i : ℕ×ℕ) := lowerWord i.1*(lowerWord i.2-(if i.1=i.2 then maxReciprocalWord i.1 else 0))*
    (scale-t (pairCutoff i.1) false (pairAddress 0 i.1 i.2))*Z*27^4
  let gap (j y : ℕ) (i : ℕ×ℕ) := 4*(j-y)-((i.1+1)+(i.2+1))
  let step := 4*((J-Y)-(J₀-Y₀))
  have positive (i : ℕ×ℕ) : 0 < D i := by
    have diagPos : 0 < diag i := by unfold diag; split <;> decide
    have vc : 0 < pairCutoff i.1 := by unfold pairCutoff rangePairCutoff; omega
    have qp : 0 < scale := by decide
    unfold D
    positivity
  have formula (j y : ℕ) (i : ℕ×ℕ) :
      rectanglePairCreditAt (t (pairCutoff i.1)) (pairCutoff i.1) 1 1 0 Z j y i.1 i.2 (lowerWord i.1) (lowerWord i.2) =
        density i*gap j y i/(D i*y) := by
    simp only [rectanglePairCreditAt,density,gap,D,diag,pairAddress,rangePairAddress,rectanglePairAddress]
    congr 1
    ring
  have grow (i : ℕ×ℕ) (live : i∈tiles K Z J₀ Y₀ b) : gap J Y i=gap J₀ Y₀ i+step := by
    unfold tiles localFineTiles at live
    have old := (mem_filter.mp live).2.2.2
    unfold gap step
    omega
  have first : ((boxWord t K Z J₀ Y₀ b):ℝ) =
      ∑ i∈tiles K Z J₀ Y₀ b, ((density i*gap J₀ Y₀ i/(D i*Y₀):ℕ):ℝ) := by
    simp only [boxWord, Nat.cast_sum,formula]
  have final : ((boxWord t K Z J Y b):ℝ) =
      ∑ i∈tiles K Z J₀ Y₀ b, ((density i*(gap J₀ Y₀ i+step)/(D i*Y):ℕ):ℝ) := by
    simp only [boxWord,Nat.cast_sum,formula]
    rw [←fixed]
    apply sum_congr rfl
    intro i live
    rw [grow i live]
  rw [first,final]
  exact AdaptiveD9BandPhysical.refund_with_gap_growth _ D density (gap J₀ Y₀) cp yp
    (fun i _ => positive i) capGap

theorem box_sound {n A K Z J Y : ℕ} (tables : ℕ → Table)
    (zlo : 190 ≤ Z) (ypos : 0 < Y) (jy : Y ≤ J) (np : 2 ≤ n)
    (checked : ∀ c ∈ Icc (Z+1) 252, Bounds 0 n A K (quarterPrefix c) (tables c)) (b : ℕ×ℕ) :
    (boxWord tables K Z J Y b:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ r ∈ fiber Z J Y b,
      SieveMass.pairRefundMass n A J Y r := by
  have sub : (tiles K Z J Y b).biUnion (fun i => pairs i.1 i.2) ⊆ fiber Z J Y b := by
    intro r hr
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hr
    obtain ⟨prod, order, _, live⟩ := mem_filter.mp hi
    have lo := (mem_Ico.mp (mem_product.mp prod).1).1
    have cutP : pairs i.1 i.2 ⊆ ledgerPairs Z J Y :=
      rangePairs_subset_ledger (d:=1) (by omega) (le_max_left .. |>.trans lo) order live.le
    have located : pairTileBit i = b := by
      simp only [tiles,localFineTiles_eq,physicalBitTiles,mem_filter] at hi
      exact hi.2
    obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨cutP hr,(Prod.ext (bin_log (by omega) p) (bin_log (by omega) q)).trans located⟩
  have priced : (boxWord tables K Z J Y b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ (tiles K Z J Y b).biUnion (fun i => pairs i.1 i.2), SieveMass.pairRefundMass n A J Y r := by
    unfold boxWord
    rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (pairedTiles_disjoint (tiles K Z J Y b)), mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨prod, order, live, _⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_product.mp prod).1
    have tlo : Z+1 ≤ pairCutoff i.1 := by unfold pairCutoff rangePairCutoff; omega
    have thi : pairCutoff i.1 ≤ 252 := by unfold pairCutoff rangePairCutoff; omega
    have order' : (i.1 = i.2 ∧ (1:ℕ) = 1 ∧ lowerWord i.1 = lowerWord i.2) ∨ (i.1+1 ≤ i.2) := by
      rcases eq_or_lt_of_le order with equal | lt
      · exact Or.inl ⟨equal,rfl,congrArg lowerWord equal⟩
      · exact Or.inr (Nat.succ_le_of_lt lt)
    exact rectanglePairCreditAt_sound
      (SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh)
      np (by omega) (le_max_left .. |>.trans lo) (by decide) order'
      (lowerWord_sound (by omega)) (lowerWord_sound (by omega)) ypos jy live le_rfl
      (checked _ (mem_Icc.mpr ⟨tlo,thi⟩))
  exact priced.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

private theorem sum_fibers (Z J Y : ℕ) (B : Finset (ℕ×ℕ)) (f : ℕ×ℕ → ℝ) :
    (∑ b ∈ B, ∑ r ∈ fiber Z J Y b, f r) =
      ∑ r ∈ (ledgerPairs Z J Y).filter (fun r => primePairBit r ∈ B), f r := by
  let P := (ledgerPairs Z J Y).filter (fun r => primePairBit r ∈ B)
  have h := sum_fiberwise_of_maps_to (s := P) (t := B) (g := primePairBit)
    (fun _ hr => (mem_filter.mp hr).2) f
  change _ = ∑ r ∈ P, f r
  rw [← h]
  apply sum_congr rfl
  intro b hb
  congr 1
  ext r
  simp only [P,fiber,mem_filter]
  exact ⟨fun ⟨hp,eq⟩ => ⟨⟨hp,eq.symm ▸ hb⟩,eq⟩, fun ⟨⟨hp,_⟩,eq⟩ => ⟨hp,eq⟩⟩

theorem sum_refunds {n A Z J Y : ℕ} (positive : 1 ≤ A)
    (boxes : Finset (ℕ×ℕ)) (credit : ℕ×ℕ → ℕ)
    (bound : ∀ b ∈ boxes, (credit b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ fiber Z J Y b, SieveMass.pairRefundMass n A J Y r) :
    RefundBound Z J Y n A (∑ b ∈ boxes, credit b) := by
  classical
  have total := sum_le_sum bound
  rw [←mul_sum,sum_fibers,←sum_mul,←sum_mul,←Nat.cast_sum] at total
  refine total.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply SieveMass.actual_refund positive (boundary Z) J Y _ (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2)))
  intro r hr
  obtain ⟨prod,order,lower⟩ := mem_filter.mp (mem_filter.mp hr).1
  obtain ⟨p,q⟩ := mem_product.mp prod
  exact ⟨(Nat.mem_primesBelow.mp p).2,(Nat.mem_primesBelow.mp q).2,order,lower,by linarith,le_rfl⟩

def refundWord (tables : ℕ → Table) (K Z J Y : ℕ) (boxes : Finset (ℕ×ℕ))
    (analytic : ℕ×ℕ → ℕ) : ℕ := ∑ b ∈ boxes, max (boxWord tables K Z J Y b) (analytic b)

theorem refund_sound {n A K Z J Y : ℕ} (tables : ℕ → Table)
    (zlo : 190 ≤ Z) (ypos : 0 < Y) (jy : Y ≤ J) (np : 2 ≤ n) (positive : 1 ≤ A)
    (checked : ∀ c ∈ Icc (Z+1) 252, Bounds 0 n A K (quarterPrefix c) (tables c))
    (boxes : Finset (ℕ×ℕ)) (analytic : ℕ×ℕ → ℕ)
    (analysed : ∀ b ∈ boxes, (analytic b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r = b, SieveMass.pairRefundMass n A J Y r) :
    RefundBound Z J Y n A (refundWord tables K Z J Y boxes analytic) := by
  classical
  have h (b : ℕ×ℕ) (hb : b ∈ boxes) :
      ((max (boxWord tables K Z J Y b) (analytic b):ℕ):ℝ)*Y*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ fiber Z J Y b, SieveMass.pairRefundMass n A J Y r := by
    rw [Nat.cast_max, max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
      max_mul_of_nonneg _ _ (volume_nonneg' n Z)]
    exact max_le (box_sound tables zlo ypos jy np checked b) (analysed b hb)
  exact sum_refunds positive boxes _ h

#print axioms box_sound
#print axioms boxWord_mono
#print axioms boxWord_grows_from_initial
#print axioms refund_sound

end
end OppermannP2.AdaptiveD9CompactPhysical
