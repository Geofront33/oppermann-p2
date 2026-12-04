import OppermannP2.Analytic.D9TerminalPairsBank926Wide
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff379
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff382
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff386

/-! The refined mesh uses the aligned bank and the checked cutoffs 379, 382, and 386. -/

namespace OppermannP2.D9Terminal.H971Edge

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Bounds Table scale halfTableVolume quarterPrefix)
open HalfTable.Packed
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)
open LegendreP2.DyadicPrimeMass (boundary)
open H926 (bank)
open private shortRead shortRead_correct from OppermannP2.Analytic.D9TerminalPairsBank926Wide

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def rowSizes : Array ℕ := #[230, 225, 220, 218, 214, 210, 202, 200, 198, 188, 186, 184, 182, 172, 170, 168, 166, 156, 154, 152, 150, 140, 138, 136, 134, 124, 122, 120, 118, 108, 106, 104, 102, 92, 90, 88, 86, 76, 74, 72, 70, 60, 58, 56, 54, 44, 42, 40, 38, 28, 26, 24, 22]

private def rowSize (i : ℕ) : ℕ := rowSizes[i]?.getD 0

private theorem rowSize_le {i : ℕ} (hi : i<53) : rowSize i≤230 := by
  have fits : ∀ j : Fin 53, rowSize j ≤ 230 := by decide +kernel
  exact fits ⟨i,hi⟩

private def leftEnd (i : ℕ) : ℕ := 376+2*i

private def cut (q : ℕ) : ℕ :=
  if q=378 then 379 else if q=380 ∨ q=382 then 382 else if q=386 then 386 else 8*((q+7)/8)

private theorem cut_range {q : ℕ} (lo : 376 ≤ q) (hi : q ≤ 480) :
    q ≤ cut q ∧ cut q ≤ 480 := by
  unfold cut
  split_ifs <;> omega

private theorem cut_aligned {q : ℕ} (h379 : cut q≠379) (h382 : cut q≠382) (h386 : cut q≠386) :
    cut q=8*((q+7)/8) := by
  unfold cut
  split_ifs with p1 p2 p3
  · exact False.elim (h379 (by simp [cut,p1]))
  · exact False.elim (h382 (by simp [cut,p1,p2]))
  · exact False.elim (h386 (by simp [cut,p3]))
  · rfl

private noncomputable def physicalBank (q : ℕ) : Rows :=
  if q=379 then TerminalCutoff379.output else if q=382 then TerminalCutoff382.output
  else if q=386 then TerminalCutoff386.output else bank q

private def tape379 : ℕ := packedLowerTail% TerminalCutoff379.output,6000
private def tape382 : ℕ := packedLowerTail% TerminalCutoff382.output,6000
private def tape386 : ℕ := packedLowerTail% TerminalCutoff386.output,6000

private def packedRead (q : ℕ) : Table :=
  if q=379 then fun _ s => digit tape379 ((s+3)/4-6000)
  else if q=382 then fun _ s => digit tape382 ((s+3)/4-6000)
  else if q=386 then fun _ s => digit tape386 ((s+3)/4-6000)
  else shortRead q

private theorem packed_correct {words : Rows} {tape s : ℕ}
    (known : drop (lane words false) 6000=tape) (past : 6000 ≤ (s+3)/4) :
    expandQuarter words false s=digit tape ((s+3)/4-6000) := by
  simp only [←known,digit_drop,Nat.add_sub_of_le past,expandQuarter,HalfTable.Packed.read]

private theorem read_correct {q s : ℕ} (fit : (q-368)/8<15) (past : 6000 ≤ (s+3)/4) :
    expandQuarter (physicalBank q) false s=packedRead q false s := by
  unfold physicalBank packedRead
  split_ifs
  · exact packed_correct (by rfl) past
  · exact packed_correct (by rfl) past
  · exact packed_correct (by rfl) past
  · exact shortRead_correct fit past

private def box (i j : ℕ) : QuarterRectangle :=
  let v := leftEnd i
  let p := max 374 (v-2)
  ⟨p,v,if j=0 then p else v+2*(j-1),v+2*j⟩

private theorem box_valid (i j : ℕ) : (box i j).Admissible 374 := by
  have left : max 374 (leftEnd i-2)<leftEnd i := by unfold leftEnd; omega
  cases j with
  | zero =>
    exact ⟨le_max_left _ _, left, left, Or.inl ⟨rfl,rfl⟩⟩
  | succ j =>
    simp only [box, QuarterRectangle.Admissible, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    exact ⟨le_max_left _ _, left, by omega, Or.inr (by omega)⟩

private theorem box_left (i j : ℕ) : (box i j).leftEnd=leftEnd i := rfl

private theorem box_injective : Function.Injective (fun ij : Σ _ : ℕ, ℕ => box ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have q := congrArg QuarterRectangle.leftEnd h
  have r := congrArg QuarterRectangle.rightEnd h
  unfold box leftEnd at q r
  dsimp only at q r
  have ik : i=k := by omega
  have jl : j=l := by omega
  subst k
  subst l
  rfl

private theorem box_apart {i j k l : ℕ} (diff : box i j≠box k l) :
    (box i j).Separated (box k l) := by
  have rows (a b x y : ℕ) (earlier : a<b) : (box a x).leftEnd≤(box b y).leftStart := by
    unfold box leftEnd
    dsimp only
    omega
  have columns (a x y : ℕ) (earlier : x<y) : (box a x).rightEnd≤(box a y).rightStart := by
    have next : x≤y-1 := by omega
    have nz : y≠0 := by omega
    unfold box
    simp only [nz, ite_false]
    omega
  rcases lt_trichotomy i k with p | rfl | p
  · exact Or.inl (rows i k j l p)
  · rcases lt_trichotomy j l with q | rfl | q
    · exact Or.inr (Or.inr (Or.inl (columns i j l q)))
    · exact (diff rfl).elim
    · exact Or.inr (Or.inr (Or.inr (columns i l j q)))
  · exact Or.inr (Or.inl (rows k i l j p))

private def indexes : Finset (Σ _ : ℕ, ℕ) := (range 53).sigma (fun i => range (rowSize i))

private def tiles : Finset QuarterRectangle := indexes.image (fun ij => box ij.1 ij.2)

private theorem bounds {i j : ℕ} (hi : i<53) (hj : j<rowSize i) :
    (box i j).address (offset 971)<28913 ∧ 6000≤((box i j).address (offset 971)+3)/4 := by
  have small := rowSize_le hi
  unfold QuarterRectangle.address box leftEnd offset
  dsimp only
  omega

private theorem checkpoint {i j : ℕ} (hi : i<53) :
    (box i j).leftEnd ≤ cut (box i j).leftEnd ∧ cut (box i j).leftEnd ≤ 480 :=
  cut_range (by rw [box_left]; unfold leftEnd; omega) (by rw [box_left]; unfold leftEnd; omega)

private theorem bank_bounds {n A i j : ℕ} (hn : 2^48≤n)
    (raw : (2:ℕ)^3884≤((n+1)^2-1)^4) (hi : i<53) :
    Bounds (offset 971) n A 28913 (quarterPrefix (cut (box i j).leftEnd))
      (expandQuarter (physicalBank (cut (box i j).leftEnd))) := by
  let q := cut (box i j).leftEnd
  have within : q ≤ 480 := (checkpoint (j:=j) hi).2
  have lower : 376 ≤ (box i j).leftEnd := by rw [box_left]; unfold leftEnd; omega
  have qbig : 376 ≤ q := lower.trans (checkpoint hi).1
  change Bounds (offset 971) n A 28913 (quarterPrefix q) (expandQuarter (physicalBank q))
  unfold physicalBank
  split_ifs with q379 q382 q386
  · rw [q379]
    exact TerminalCutoff379.table_sound (a:=3884) hn (by decide) raw
  · rw [q382]
    exact TerminalCutoff382.table_sound (a:=3884) hn (by decide) raw
  · rw [q386]
    exact TerminalCutoff386.table_sound (a:=3884) hn (by decide) raw
  · let idx : Fin 31 := ⟨(q-368)/8,by omega⟩
    have aligned : q=8*(((box i j).leftEnd+7)/8) := cut_aligned q379 q382 q386
    have qeq : q=368+8*idx.val := by
      change q=368+8*((q-368)/8)
      omega
    have read : bank q=TerminalAlignedH926.rows idx := by
      simp only [bank,idx,dite_eq_left (show (q-368)/8<31 from idx.isLt)]
    rw [read,qeq]
    exact TerminalAlignedH926.table_sound (a:=3884) idx hn (by decide) raw

private theorem tile_read {i j : ℕ} (hi : i<53) (hj : j<rowSize i) :
    (box i j).creditAt (expandQuarter (physicalBank (cut (box i j).leftEnd))) (cut (box i j).leftEnd)
        (offset 971) 374 3888 1898 =
      (box i j).creditAt (packedRead (cut (box i j).leftEnd)) (cut (box i j).leftEnd)
        (offset 971) 374 3888 1898 := by
  let tile := box i j
  have valid := box_valid i j
  have route : (cut tile.leftEnd-368)/8<15 := by
    have bound := (checkpoint (j:=j) hi).2
    change (cut (box i j).leftEnd-368)/8<15
    omega
  have address : rectanglePairAddress (4*(tile.leftEnd-tile.leftStart)) (4*(tile.rightEnd-tile.rightStart))
      (offset 971) (4*tile.leftStart) (4*tile.rightStart)=tile.address (offset 971) := by
    have left := valid.2.1
    have right := valid.2.2.1
    unfold rectanglePairAddress QuarterRectangle.address
    dsimp only [tile] at *
    omega
  unfold QuarterRectangle.creditAt rectanglePairCreditAt
  rw [address, read_correct route (bounds hi hj).2]

private def rowQuote (i : ℕ) : ℕ :=
  ((List.range (rowSize i)).map fun j =>
    let b := box i j
    b.creditAt (packedRead (cut b.leftEnd)) (cut b.leftEnd) (offset 971) 374 3888 1898).sum

private def quotedRows : Array ℕ := #[13517170188, 12873218660, 12248756052, 11967329095, 11477474962, 11000590193, 10135628483, 9888263428, 9645416470, 8663651706, 8440612769, 8221754120, 8006951600, 7127379323, 6931011499, 6738455626, 6549726552, 5766775456, 5595162845, 5427090281, 5262383146, 4571364061, 4422784511, 4277344877, 4135043875, 3531744164, 3404528938, 3280252819, 3158857853, 2639463467, 2532263466, 2427754597, 2325889949, 1887174111, 1798725039, 1712754575, 1629243187, 1268362157, 1197553953, 1129053527, 1062827904, 777366792, 723236734, 671245735, 621373886, 409329273, 371016453, 334708147, 300384459, 160129854, 136903544, 115561721, 96084695]

private def quotedRow (i : ℕ) : ℕ := quotedRows[i]?.getD 0

private theorem checked0 : rowQuote 0=quotedRow 0 := by decide +kernel
private theorem checked1 : rowQuote 1=quotedRow 1 := by decide +kernel
private theorem checked2 : rowQuote 2=quotedRow 2 := by decide +kernel
private theorem checked3 : rowQuote 3=quotedRow 3 := by decide +kernel
private theorem checked4 : rowQuote 4=quotedRow 4 := by decide +kernel
private theorem checked5 : rowQuote 5=quotedRow 5 := by decide +kernel
private theorem checked6 : rowQuote 6=quotedRow 6 := by decide +kernel
private theorem checked7 : rowQuote 7=quotedRow 7 := by decide +kernel
private theorem checked8 : rowQuote 8=quotedRow 8 := by decide +kernel
private theorem checked9 : rowQuote 9=quotedRow 9 := by decide +kernel
private theorem checked10 : rowQuote 10=quotedRow 10 := by decide +kernel
private theorem checked11 : rowQuote 11=quotedRow 11 := by decide +kernel
private theorem checked12 : rowQuote 12=quotedRow 12 := by decide +kernel
private theorem checked13 : rowQuote 13=quotedRow 13 := by decide +kernel
private theorem checked14 : rowQuote 14=quotedRow 14 := by decide +kernel
private theorem checked15 : rowQuote 15=quotedRow 15 := by decide +kernel
private theorem checked16 : rowQuote 16=quotedRow 16 := by decide +kernel
private theorem checked17 : rowQuote 17=quotedRow 17 := by decide +kernel
private theorem checked18 : rowQuote 18=quotedRow 18 := by decide +kernel
private theorem checked19 : rowQuote 19=quotedRow 19 := by decide +kernel
private theorem checked20 : rowQuote 20=quotedRow 20 := by decide +kernel
private theorem checked21 : rowQuote 21=quotedRow 21 := by decide +kernel
private theorem checked22 : rowQuote 22=quotedRow 22 := by decide +kernel
private theorem checked23 : rowQuote 23=quotedRow 23 := by decide +kernel
private theorem checked24 : rowQuote 24=quotedRow 24 := by decide +kernel
private theorem checked25 : rowQuote 25=quotedRow 25 := by decide +kernel
private theorem checked26 : rowQuote 26=quotedRow 26 := by decide +kernel
private theorem checked27 : rowQuote 27=quotedRow 27 := by decide +kernel
private theorem checked28 : rowQuote 28=quotedRow 28 := by decide +kernel
private theorem checked29 : rowQuote 29=quotedRow 29 := by decide +kernel
private theorem checked30 : rowQuote 30=quotedRow 30 := by decide +kernel
private theorem checked31 : rowQuote 31=quotedRow 31 := by decide +kernel
private theorem checked32 : rowQuote 32=quotedRow 32 := by decide +kernel
private theorem checked33 : rowQuote 33=quotedRow 33 := by decide +kernel
private theorem checked34 : rowQuote 34=quotedRow 34 := by decide +kernel
private theorem checked35 : rowQuote 35=quotedRow 35 := by decide +kernel
private theorem checked36 : rowQuote 36=quotedRow 36 := by decide +kernel
private theorem checked37 : rowQuote 37=quotedRow 37 := by decide +kernel
private theorem checked38 : rowQuote 38=quotedRow 38 := by decide +kernel
private theorem checked39 : rowQuote 39=quotedRow 39 := by decide +kernel
private theorem checked40 : rowQuote 40=quotedRow 40 := by decide +kernel
private theorem checked41 : rowQuote 41=quotedRow 41 := by decide +kernel
private theorem checked42 : rowQuote 42=quotedRow 42 := by decide +kernel
private theorem checked43 : rowQuote 43=quotedRow 43 := by decide +kernel
private theorem checked44 : rowQuote 44=quotedRow 44 := by decide +kernel
private theorem checked45 : rowQuote 45=quotedRow 45 := by decide +kernel
private theorem checked46 : rowQuote 46=quotedRow 46 := by decide +kernel
private theorem checked47 : rowQuote 47=quotedRow 47 := by decide +kernel
private theorem checked48 : rowQuote 48=quotedRow 48 := by decide +kernel
private theorem checked49 : rowQuote 49=quotedRow 49 := by decide +kernel
private theorem checked50 : rowQuote 50=quotedRow 50 := by decide +kernel
private theorem checked51 : rowQuote 51=quotedRow 51 := by decide +kernel
private theorem checked52 : rowQuote 52=quotedRow 52 := by decide +kernel

private theorem all_rows (i : Fin 53) : rowQuote i=quotedRow i := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52

private theorem quote_eq : (∑ i∈range 53,rowQuote i)=242595130777 := by
  have replace : (∑ i∈range 53,rowQuote i)=∑ i∈range 53,quotedRow i := by
    apply sum_congr rfl
    intro i inside
    exact all_rows ⟨i,mem_range.mp inside⟩
  rw [replace]
  decide +kernel

private theorem credit_eq :
    (∑ b∈tiles,b.creditAt (expandQuarter (physicalBank (cut b.leftEnd))) (cut b.leftEnd)
        (offset 971) 374 3888 1898)=242595130777 := by
  rw [←quote_eq]
  unfold tiles indexes
  rw [sum_image (fun _ _ _ _ same => box_injective same),sum_sigma]
  apply sum_congr rfl
  intro i ir
  unfold rowQuote
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro j jr
  exact tile_read (mem_range.mp ir) (mem_range.mp jr)

theorem refund_read {n A : ℕ} (hn : 2^48≤n) (hA : 1≤A)
    (raw : (2:ℕ)^3884≤((n+1)^2-1)^4) :
    (242595130777:ℝ)*1898*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund 3888 1898 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have sound := QuarterRectangle.creditAt_sum_sound theta ratio (offset:=offset 971) (J:=3888)
    (limit:=28913) small hA (by decide : 160≤374) (by decide : 0<1898) (by decide)
    tiles (fun q => expandQuarter (physicalBank q)) cut
    (fun b hb => by
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
      obtain ⟨ir,jr⟩ := mem_sigma.mp ij
      exact ⟨box_valid i j,(bounds (mem_range.mp ir) (mem_range.mp jr)).1,(checkpoint (mem_range.mp ir)).1⟩)
    (fun b hb c hc ne => by
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hb
      obtain ⟨⟨k,l⟩,_,rfl⟩ := mem_image.mp hc
      exact box_apart ne)
    (fun b hb => by
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
      exact bank_bounds hn raw (mem_range.mp (mem_sigma.mp ij).1))
  rw [credit_eq] at sound
  exact sound

#print axioms refund_read

end OppermannP2.D9Terminal.H971Edge
