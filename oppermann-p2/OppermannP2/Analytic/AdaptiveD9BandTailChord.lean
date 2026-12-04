import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! Reuse the same physical marker tail bound for any parity run with an
affine trim and a fixed initial marker split. -/

namespace OppermannP2.AdaptiveD9BandPhysical

open Finset HalfTable
open HalfTable.Packed (Rows read expandQuarter)
open LegendreP2.FiniteSieve.SimdWords (digit)

set_option Elab.async false

private def fineIndex (Y : ℕ) (i : ℕ×ℕ) : ℕ := 4*(Y-i.1)+i.2
private def fineDistance (i : ℕ×ℕ) : ℕ := 4*i.1-i.2
private def commonLog (base cut : ℕ) (i : ℕ×ℕ) : ℕ := 69*(4*max (base-i.1) cut+i.2)/1600
private def cofactor (tape stop cut : ℕ) (i : ℕ×ℕ) : ℕ := scale+digit tape (stop-cut-i.1)

def tailMarkWord (tape base stop cut y d u : ℕ) : ℕ :=
  markEnvelopeWord (fineDistance (d,u)) (fineIndex y (d,u)) stop (commonLog base cut (d,u))
    (cofactor tape stop cut (d,u))

def commonMarkWord (tape base stop cut y : ℕ) : ℕ :=
  ∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailMarkWord tape base stop cut y d u

def extraMarkWord (tape base stop cut steps : ℕ) : ℕ :=
  ∑ d∈Ioc (base-cut) (base-cut+steps), ∑ u∈range 4, tailMarkWord tape base stop cut (cut+d) d u

private noncomputable def tailEnvelope (tape base stop cut Y : ℕ) (i : ℕ×ℕ) : ℝ :=
  markEnvelope ((fineDistance i:ℝ)/4) stop (commonLog base cut i) (cofactor tape stop cut i) (fineIndex Y i)

private theorem commonLog_pos (base cut d u : ℕ) (safe : 16 ≤ cut) : 0 < commonLog base cut (d,u) := by
  have room : cut ≤ max (base-d) cut := le_max_right ..
  unfold commonLog
  omega

private theorem mark_readout (w : Rows) {tape base stop cut Y shift lastShift : ℕ}
    (words : ∀ j < stop-cut,digit tape j=read w true (lastShift/4+(cut+1)+j))
    (aligned : lastShift%4=0) (parity : shift+4*Y=lastShift+4*stop)
    (safe : 16 ≤ cut) (lo : base ≤ Y) (hi : Y ≤ stop) {d u : ℕ}
    (first : 1 ≤ d) (last : d ≤ Y-cut) (fine : u < 4) :
    (Y:ℝ)*FineD9.markedWord (fun b s => expandQuarter w b (shift+s)) 0 (fineIndex Y (d,u)) Y ≤ 
      tailEnvelope tape base stop cut Y (d,u) := by
  have logFit : commonLog base cut (d,u) ≤ 69*(4*(Y-d)+u)/1600 := by
    unfold commonLog
    apply Nat.div_le_div_right
    have within : max (base-d) cut ≤ Y-d := max_le (by omega) (by omega)
    apply Nat.mul_le_mul_left
    omega
  have bound := shifted_markEnvelope w (Y:=Y) (d:=d) (u:=u) (L:=commonLog base cut (d,u))
    (by omega) hi (by omega) fine aligned parity (by omega) (commonLog_pos base cut d u safe) logFit
  have readout := words (stop-cut-d) (by omega)
  rw [show lastShift/4+(cut+1)+(stop-cut-d)=lastShift/4+stop-d+1 by omega] at readout
  have distance : (d:ℝ)-(u:ℝ)/4 = ((4*d-u:ℕ):ℝ)/4 := by
    push_cast [Nat.cast_sub (show u ≤ 4*d by omega)]
    ring
  rw [←readout,distance] at bound
  simpa only [tailEnvelope,fineIndex,fineDistance,cofactor,Nat.cast_ofNat] using bound

private theorem tailEnvelope_word (tape base stop cut Y d u : ℕ) (safe : 16 ≤ cut) (low : cut+d ≤ Y) :
    tailEnvelope tape base stop cut Y (d,u) ≤ tailMarkWord tape base stop cut Y d u := by
  exact markEnvelope_le_word _ _ _ _ _ (by unfold fineIndex; omega) (commonLog_pos base cut d u safe)

private theorem common_tail_chord (tape base stop cut Y : ℕ) (safe : 16 ≤ cut) (start : cut < base)
    (span : base < stop) (lo : base ≤ Y) (hi : Y ≤ stop) :
    let r := ((Y:ℝ)-base)/((stop:ℝ)-base)
    (∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailEnvelope tape base stop cut Y (d,u)) ≤ 
      (1-r)*(commonMarkWord tape base stop cut base:ℝ)+r*(commonMarkWord tape base stop cut stop:ℝ) := by
  let r := ((Y:ℝ)-base)/((stop:ℝ)-base)
  have loR : (base:ℝ) ≤ Y := by exact_mod_cast lo
  have hiR : (Y:ℝ) ≤ stop := by exact_mod_cast hi
  have positiveSpan : 0 < (stop:ℝ)-base := sub_pos.mpr (by exact_mod_cast span)
  have left : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one₀ positiveSpan).mpr (sub_le_sub_right hiR _))
  have right : 0 ≤ r := div_nonneg (sub_nonneg.mpr loR) positiveSpan.le
  have chord := markEnvelope_chord (Icc 1 (base-cut) ×ˢ range 4) (fun i => (fineDistance i:ℝ)/4)
    (fun _ => stop) (fun i => commonLog base cut i) (fun i => cofactor tape stop cut i)
    (fun i => fineIndex base i) (fun i => fineIndex stop i) (fun i => fineIndex Y i)
    left right (by ring)
    (fun i live => by
      obtain ⟨hd,hu⟩ := mem_product.mp live
      have dmin := (mem_Icc.mp hd).1
      have dmax := (mem_Icc.mp hd).2
      have uhi := mem_range.mp hu
      refine ⟨?_,Nat.cast_nonneg _,?_,?_⟩
      · have h : 1 ≤ fineDistance i := by unfold fineDistance; omega
        exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by norm_num; exact_mod_cast h)
      · exact_mod_cast (show 4 ≤ fineIndex base i by unfold fineIndex; omega)
      · exact_mod_cast (show 4 ≤ fineIndex stop i by unfold fineIndex; omega))
    (fun i live => by
      obtain ⟨hd,_⟩ := mem_product.mp live
      have h := (mem_Icc.mp hd).2
      simp only [fineIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show i.1 ≤ Y by omega),
        Nat.cast_sub (show i.1 ≤ base by omega),Nat.cast_sub (show i.1 ≤ stop by omega)]
      dsimp [r]
      field_simp [positiveSpan.ne']
      ring)
  simp only [sum_product] at chord
  have interpolated : (∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailEnvelope tape base stop cut Y (d,u)) ≤ 
      (1-r)*(∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailEnvelope tape base stop cut base (d,u))+
      r*(∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailEnvelope tape base stop cut stop (d,u)) := by
    simpa only [tailEnvelope] using chord
  refine interpolated.trans ?_
  have rounded (a : ℕ) (ha : base ≤ a) :
      (∑ d∈Icc 1 (base-cut), ∑ u∈range 4, tailEnvelope tape base stop cut a (d,u)) ≤ commonMarkWord tape base stop cut a := by
    simp only [commonMarkWord,Nat.cast_sum]
    exact sum_le_sum (fun d hd => sum_le_sum fun u _ => tailEnvelope_word tape base stop cut a d u safe (by
      have fit := (mem_Icc.mp hd).2
      omega))
  exact add_le_add (mul_le_mul_of_nonneg_left (rounded base le_rfl) left)
    (mul_le_mul_of_nonneg_left (rounded stop span.le) right)

private theorem extra_tail_bound (tape base stop cut Y : ℕ) (safe : 16 ≤ cut) (start : cut ≤ base) (lo : base ≤ Y) :
    (∑ d∈Ioc (base-cut) (Y-cut), ∑ u∈range 4, tailEnvelope tape base stop cut Y (d,u)) ≤ 
      extraMarkWord tape base stop cut (Y-base) := by
  have equal : base-cut+(Y-base)=Y-cut := by omega
  simp only [extraMarkWord,Nat.cast_sum,equal]
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro u hu
  obtain ⟨dlo,dhi⟩ := mem_Ioc.mp hd
  have up := mem_range.mp hu
  have distance : (1:ℝ)/4 ≤ (fineDistance (d,u):ℝ)/4 := by
    have h : 1 ≤ fineDistance (d,u) := by unfold fineDistance; omega
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by norm_num; exact_mod_cast h)
  have mono := markEnvelope_antitone stop (commonLog base cut (d,u)) (cofactor tape stop cut (d,u))
    distance (Nat.cast_nonneg _) (a:=(fineIndex (cut+d) (d,u):ℝ)) (b:=(fineIndex Y (d,u):ℝ))
    (by apply Set.mem_Ici.mpr; exact_mod_cast (show 4 ≤ fineIndex (cut+d) (d,u) by unfold fineIndex; omega))
    (by apply Set.mem_Ici.mpr; exact_mod_cast (show 4 ≤ fineIndex Y (d,u) by unfold fineIndex; omega))
    (by exact_mod_cast (show fineIndex (cut+d) (d,u) ≤ fineIndex Y (d,u) by unfold fineIndex; omega))
  exact mono.trans (tailEnvelope_word tape base stop cut (cut+d) d u safe le_rfl)

/-- A physical marker tail uses two rounded common sums plus the newly entered
cells. The fixed packed tape is addressed by distance to the trim. -/
theorem physical_mark_of_tape (w : Rows) {tape base stop firstMark Z Y shift lastShift : ℕ}
    (words : ∀ j < stop-4*firstMark,digit tape j=read w true (lastShift/4+(4*firstMark+1)+j))
    (aligned : lastShift%4=0) (parity : shift+4*Y=lastShift+4*stop)
    (safe : 16 ≤ 4*firstMark) (cutoff : Z ≤ 4*firstMark) (start : 4*firstMark < base)
    (span : base < stop) (lo : base ≤ Y) (hi : Y ≤ stop) :
    let cut := 4*firstMark
    let r := ((Y:ℝ)-base)/((stop:ℝ)-base)
    (Y:ℝ)*(∑ i∈Icc firstMark ((Y-1)/4), FineD9.markedBitWords (fun b s => expandQuarter w b (shift+s)) 0 Z Y i:ℕ) ≤ 
      (1-r)*(commonMarkWord tape base stop cut base:ℝ)+r*(commonMarkWord tape base stop cut stop:ℝ)+
        extraMarkWord tape base stop cut (Y-base) := by
  dsimp only
  let cut := 4*firstMark
  change 16 ≤ cut at safe
  change cut < base at start
  have grouped := tailWords_le_fine (fun b s => expandQuarter w b (shift+s)) (Y:=Y) cutoff
  have casts := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr grouped : (_:ℝ) ≤ _) (Nat.cast_nonneg Y)
  simp only [Nat.cast_sum,mul_sum] at casts ⊢
  have fineBound : (∑ d∈Icc 1 (Y-cut), ∑ u∈range 4,
      (Y:ℝ)*FineD9.markedWord (fun b s => expandQuarter w b (shift+s)) 0 (fineIndex Y (d,u)) Y) ≤ 
      ∑ d∈Icc 1 (Y-cut), ∑ u∈range 4, tailEnvelope tape base stop cut Y (d,u) := by
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro u hu
    obtain ⟨dl,dr⟩ := mem_Icc.mp hd
    exact mark_readout w words aligned parity safe lo hi dl dr (mem_range.mp hu)
  refine casts.trans (fineBound.trans ?_)
  have join : Icc 1 (Y-cut)=Icc 1 (base-cut) ∪ Ioc (base-cut) (Y-cut) := by
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have separate : Disjoint (Icc 1 (base-cut)) (Ioc (base-cut) (Y-cut)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    have le := (mem_Icc.mp h₁).2
    have gt := (mem_Ioc.mp h₂).1
    omega
  rw [join,sum_union separate]
  exact add_le_add (common_tail_chord tape base stop cut Y safe start span lo hi)
    (extra_tail_bound tape base stop cut Y safe start.le lo)

#print axioms physical_mark_of_tape

end OppermannP2.AdaptiveD9BandPhysical
