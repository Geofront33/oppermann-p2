import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalMarkArithmetic

/-! Bound all physical marked primes in the band from the two checked tail tapes. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

open Finset HalfTable AdaptiveD9BandPhysical
open HalfTable.Packed (Rows read expandQuarter)
open HalfTable.Packed.AdaptiveD9CompactD3
open LegendreP2.FiniteSieve.SimdWords (digit)

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private def fineIndex (Y : ℕ) (i : ℕ×ℕ) : ℕ := 4*(Y-i.1)+i.2
private def fineDistance (i : ℕ×ℕ) : ℕ := 4*i.1-i.2
private def commonLog (i : ℕ×ℕ) : ℕ := 69*(4*max (979-i.1) 892+i.2)/1600
private def cofactor (tape : ℕ) (i : ℕ×ℕ) : ℕ := scale+digit tape (90-i.1)

private def tailEnvelope (tape Y : ℕ) (i : ℕ×ℕ) : ℝ :=
  markEnvelope ((fineDistance i:ℝ)/4) 982 (commonLog i) (cofactor tape i) (fineIndex Y i)

private theorem mark_readout (w : Rows) {tape Y shift lastShift : ℕ}
    (words : ∀ j < 90,digit tape j=read w true (lastShift/4+893+j))
    (aligned : lastShift%4=0) (parity : shift+4*Y=lastShift+4*982)
    (lo : 979 ≤ Y) (hi : Y ≤ 982) {d u : ℕ} (first : 1 ≤ d) (last : d ≤ Y-892) (fine : u < 4) :
    (Y:ℝ)*FineD9.markedWord (fun b s => expandQuarter w b (shift+s)) 0 (fineIndex Y (d,u)) Y ≤
      tailEnvelope tape Y (d,u) := by
  have logFit : commonLog (d,u) ≤ 69*(4*(Y-d)+u)/1600 := by
    unfold commonLog
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    omega
  have bound := shifted_markEnvelope w (Y:=Y) (d:=d) (u:=u) (L:=commonLog (d,u))
    (by omega) hi (by omega) fine aligned parity (by omega) (by unfold commonLog; omega) logFit
  have readout := words (90-d) (by omega)
  rw [show lastShift/4+893+(90-d)=lastShift/4+982-d+1 by omega] at readout
  have distance : (d:ℝ)-(u:ℝ)/4 = ((4*d-u:ℕ):ℝ)/4 := by
    push_cast [Nat.cast_sub (show u ≤ 4*d by omega)]
    ring
  rw [←readout,distance] at bound
  simpa only [tailEnvelope,fineIndex,fineDistance,cofactor,Nat.cast_ofNat] using bound

private theorem tailEnvelope_word (tape Y d u : ℕ) (low : 892+d ≤ Y) :
    tailEnvelope tape Y (d,u) ≤ tailMarkWord tape 979 982 892 Y d u := by
  exact markEnvelope_le_word _ _ _ _ _ (by unfold fineIndex; omega) (by unfold commonLog; omega)

private theorem common_tail_chord (tape Y : ℕ) (lo : 979 ≤ Y) (hi : Y ≤ 982) :
    let r := ((Y:ℝ)-979)/3
    (∑ d∈Icc 1 87, ∑ u∈range 4, tailEnvelope tape Y (d,u)) ≤
      (1-r)*(commonMarkWord tape 979 982 892 979:ℝ)+r*(commonMarkWord tape 979 982 892 982:ℝ) := by
  let r := ((Y:ℝ)-979)/3
  have loR : (979:ℝ) ≤ Y := by exact_mod_cast lo
  have hiR : (Y:ℝ) ≤ 982 := by exact_mod_cast hi
  have left : 0 ≤ 1-r := by dsimp [r]; linarith
  have right : 0 ≤ r := by dsimp [r]; linarith
  have chord := markEnvelope_chord (Icc 1 87 ×ˢ range 4) (fun i => (fineDistance i:ℝ)/4)
    (fun _ => 982) (fun i => commonLog i) (fun i => cofactor tape i)
    (fun i => fineIndex 979 i) (fun i => fineIndex 982 i) (fun i => fineIndex Y i)
    left right (by ring)
    (fun i live => by
      obtain ⟨hd,hu⟩ := mem_product.mp live
      have dmin := (mem_Icc.mp hd).1
      have dmax := (mem_Icc.mp hd).2
      have uhi := mem_range.mp hu
      refine ⟨?_,Nat.cast_nonneg _,?_,?_⟩
      · have h : 1 ≤ fineDistance i := by unfold fineDistance; omega
        exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by norm_num; exact_mod_cast h)
      · exact_mod_cast (show 4 ≤ fineIndex 979 i by unfold fineIndex; omega)
      · exact_mod_cast (show 4 ≤ fineIndex 982 i by unfold fineIndex; omega))
    (fun i live => by
      obtain ⟨hd,_⟩ := mem_product.mp live
      have h := (mem_Icc.mp hd).2
      simp only [fineIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show i.1 ≤ Y by omega),
        Nat.cast_sub (show i.1 ≤ 979 by omega),Nat.cast_sub (show i.1 ≤ 982 by omega),r]
      ring)
  simp only [sum_product] at chord
  have interpolated : (∑ d∈Icc 1 87, ∑ u∈range 4, tailEnvelope tape Y (d,u)) ≤
      (1-r)*(∑ d∈Icc 1 87, ∑ u∈range 4, tailEnvelope tape 979 (d,u))+
      r*(∑ d∈Icc 1 87, ∑ u∈range 4, tailEnvelope tape 982 (d,u)) := by
    simpa only [tailEnvelope] using chord
  refine interpolated.trans ?_
  have endpoints (a : ℕ) (ha : 979 ≤ a) :
      (∑ d∈Icc 1 87, ∑ u∈range 4, tailEnvelope tape a (d,u)) ≤ commonMarkWord tape 979 982 892 a := by
    simp only [commonMarkWord,Nat.cast_sum]
    exact sum_le_sum (fun d hd => sum_le_sum fun u _ => tailEnvelope_word tape a d u (by
      have fit := (mem_Icc.mp hd).2
      omega))
  exact add_le_add (mul_le_mul_of_nonneg_left (endpoints 979 (by decide)) left)
    (mul_le_mul_of_nonneg_left (endpoints 982 (by decide)) right)

private theorem extra_tail_bound (tape Y : ℕ) :
    (∑ d∈Ioc 87 (Y-892), ∑ u∈range 4, tailEnvelope tape Y (d,u)) ≤ extraMarkWord tape 979 982 892 (Y-979) := by
  have equal : Ioc 87 (Y-892)=Ioc 87 (87+(Y-979)) := by
    ext d
    simp only [mem_Ioc]
    omega
  simp only [extraMarkWord,Nat.cast_sum,show 979-892=87 by decide,←equal]
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro u hu
  obtain ⟨dlo,dhi⟩ := mem_Ioc.mp hd
  have up := mem_range.mp hu
  have distance : (1:ℝ)/4 ≤ (fineDistance (d,u):ℝ)/4 := by
    have h : 1 ≤ fineDistance (d,u) := by unfold fineDistance; omega
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by norm_num; exact_mod_cast h)
  have mono := markEnvelope_antitone 982 (commonLog (d,u)) (cofactor tape (d,u)) distance (Nat.cast_nonneg _)
    (a:=(fineIndex (892+d) (d,u):ℝ)) (b:=(fineIndex Y (d,u):ℝ))
    (by apply Set.mem_Ici.mpr; exact_mod_cast (show 4 ≤ fineIndex (892+d) (d,u) by unfold fineIndex; omega))
    (by apply Set.mem_Ici.mpr; exact_mod_cast (show 4 ≤ fineIndex Y (d,u) by unfold fineIndex; omega))
    (by exact_mod_cast (show fineIndex (892+d) (d,u) ≤ fineIndex Y (d,u) by unfold fineIndex; omega))
  exact mono.trans (tailEnvelope_word tape (892+d) d u le_rfl)

private theorem physical_mark_of_tape (w : Rows) {tape Y shift lastShift : ℕ}
    (words : ∀ j < 90,digit tape j=read w true (lastShift/4+893+j))
    (aligned : lastShift%4=0) (parity : shift+4*Y=lastShift+4*982)
    (lo : 979 ≤ Y) (hi : Y ≤ 982) :
    let r := ((Y:ℝ)-979)/3
    (Y:ℝ)*(∑ i∈Icc 223 ((Y-1)/4), FineD9.markedBitWords (fun b s => expandQuarter w b (shift+s)) 0 194 Y i:ℕ) ≤
      (1-r)*(commonMarkWord tape 979 982 892 979:ℝ)+r*(commonMarkWord tape 979 982 892 982:ℝ)+
        extraMarkWord tape 979 982 892 (Y-979) := by
  dsimp only
  have grouped := tailWords_le_fine (fun b s => expandQuarter w b (shift+s)) (Z:=194) (lo:=223) (Y:=Y) (by decide)
  have casts := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr grouped : (_:ℝ) ≤ _) (Nat.cast_nonneg Y)
  simp only [Nat.cast_sum,mul_sum,show 4*223=892 by decide] at casts ⊢
  have fineBound : (∑ d∈Icc 1 (Y-892), ∑ u∈range 4,
      (Y:ℝ)*FineD9.markedWord (fun b s => expandQuarter w b (shift+s)) 0 (fineIndex Y (d,u)) Y) ≤
      ∑ d∈Icc 1 (Y-892), ∑ u∈range 4, tailEnvelope tape Y (d,u) := by
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro u hu
    obtain ⟨dl,dr⟩ := mem_Icc.mp hd
    exact mark_readout w words aligned parity lo hi dl dr (mem_range.mp hu)
  refine casts.trans (fineBound.trans ?_)
  have join : Icc 1 (Y-892)=Icc 1 87 ∪ Ioc 87 (Y-892) := by
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have separate : Disjoint (Icc 1 87) (Ioc 87 (Y-892)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    have le := (mem_Icc.mp h₁).2
    have gt := (mem_Ioc.mp h₂).1
    omega
  rw [join,sum_union separate]
  exact add_le_add (common_tail_chord tape Y lo hi) (extra_tail_bound tape Y)

def physicalMarkUpper (k : Fin 8) : ℝ :=
  let r := (((trim k):ℝ)-979)/3
  if localHeight k%2=0 then (1-r)*256785909316678+r*255956330487292+4551684401637*(trim k-979:ℕ)
  else (1-r)*255355208564287+r*254530218781037+4534729162712*(trim k-979:ℕ)

theorem physical_mark_tail (k : Fin 8) :
    (trim k:ℝ)*(∑ i∈Icc 223 ((trim k-1)/4), FineD9.markedBitWords (tables k 194) 0 194 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 979 ≤ trim k := by unfold trim; omega
  have hi : trim k ≤ 982 := by unfold trim; omega
  let t : Fin 4 := ⟨trim k-979,by omega⟩
  by_cases even : localHeight k%2=0
  · have geometry : Shared2008.Readout.shift (localHeight k)+4*trim k=4+4*982 := by
      unfold Shared2008.Readout.shift HalfTable.Packed.AdaptiveD9CompactD3.AnchoredSeed.offset localHeight trim at *
      omega
    have physical := physical_mark_of_tape Shared2008.Through252.row1 (tape:=markTape2000) (lastShift:=4)
      markTape2000_read (by decide) geometry lo hi
    rw [commonMark2000_lo,commonMark2000_hi] at physical
    have extra : (extraMarkWord markTape2000 979 982 892 (trim k-979):ℝ) ≤ 4551684401637*(trim k-979:ℕ) := by
      exact_mod_cast extraMark2000 t
    unfold physicalMarkUpper
    rw [ite_eq_left even]
    rw [tables,ite_eq_left even]
    exact physical.trans (add_le_add_right extra _)
  · have geometry : Shared2007.Readout.shift (localHeight k)+4*trim k=0+4*982 := by
      unfold Shared2007.Readout.shift HalfTable.Packed.AdaptiveD9CompactD3.AnchoredSeed.offset localHeight trim at *
      omega
    have physical := physical_mark_of_tape Shared2007.Through252.row1 (tape:=markTape2001) (lastShift:=0)
      markTape2001_read (by decide) geometry lo hi
    rw [commonMark2001_lo,commonMark2001_hi] at physical
    have extra : (extraMarkWord markTape2001 979 982 892 (trim k-979):ℝ) ≤ 4534729162712*(trim k-979:ℕ) := by
      exact_mod_cast extraMark2001 t
    unfold physicalMarkUpper
    rw [ite_eq_right even]
    rw [tables,ite_eq_right even]
    exact physical.trans (add_le_add_right extra _)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
