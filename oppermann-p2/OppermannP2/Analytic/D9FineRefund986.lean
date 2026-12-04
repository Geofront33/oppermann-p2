import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! The two-step refund uses the same aligned physical rows as H926Wide. -/

namespace OppermannP2.D9Terminal.H986Edge

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Bounds Table scale halfTableVolume quarterPrefix)
open HalfTable.Packed
open LegendreP2.DyadicPrimeMass (boundary)
open H926 (bank)
open private shortRead shortRead_correct from OppermannP2.Analytic.D9TerminalPairsBank926Wide

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def rowSizes : Array ℕ := #[245, 233, 229, 217, 213, 201, 197, 185, 181, 169, 165, 153, 149, 137, 133, 121, 117, 105, 101, 89, 85, 73, 69, 57, 53, 41, 37]

private def rowSize (i : ℕ) : ℕ := rowSizes[i]?.getD 0

private theorem rowSize_le {i : ℕ} (hi : i<27) : rowSize i≤245 := by
  have fits : ∀ j : Fin 27, rowSize j ≤ 245 := by decide +kernel
  exact fits ⟨i,hi⟩

private def leftEnd (i : ℕ) : ℕ := 376+4*i

private def cut (q : ℕ) : ℕ := 8*((q+7)/8)

private def box (i j : ℕ) : QuarterRectangle :=
  let v := leftEnd i
  let p := max 374 (v-4)
  ⟨p,v,if j=0 then p else v+2*(j-1),v+2*j⟩

private theorem box_valid (i j : ℕ) : (box i j).Admissible 374 := by
  have left : max 374 (leftEnd i-4)<leftEnd i := by unfold leftEnd; omega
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

private def indexes : Finset (Σ _ : ℕ, ℕ) := (range 27).sigma (fun i => range (rowSize i))

private def tiles : Finset QuarterRectangle := indexes.image (fun ij => box ij.1 ij.2)

private theorem bounds {i j : ℕ} (hi : i<27) (hj : j<rowSize i) :
    (box i j).address (offset 986)<28913 ∧ 6000≤((box i j).address (offset 986)+3)/4 := by
  have small := rowSize_le hi
  unfold QuarterRectangle.address box leftEnd offset
  dsimp only
  omega

private theorem before_cut (i j : ℕ) : (box i j).leftEnd≤cut (box i j).leftEnd := by
  unfold box leftEnd cut
  dsimp only
  omega

private theorem bank_bounds {n A i j : ℕ} (hn : 2^48≤n)
    (raw : (2:ℕ)^3944≤((n+1)^2-1)^4) (hi : i<27) :
    Bounds (offset 986) n A 28913 (quarterPrefix (cut (box i j).leftEnd))
      (expandQuarter (bank (cut (box i j).leftEnd))) := by
  let q := cut (box i j).leftEnd
  have small : (q-368)/8<15 := by
    unfold q cut box leftEnd
    dsimp only
    omega
  let idx : Fin 31 := ⟨(q-368)/8,by omega⟩
  have qeq : q=368+8*idx.val := by
    change q=368+8*((q-368)/8)
    unfold q cut box leftEnd
    dsimp only
    omega
  have read : bank q=TerminalAlignedH926.rows idx := by
    simp only [bank,idx,dite_eq_left (show (q-368)/8<31 by omega)]
  change Bounds (offset 986) n A 28913 (quarterPrefix q) (expandQuarter (bank q))
  rw [read,qeq]
  exact TerminalAlignedH926.table_sound (a:=3944) idx hn (by decide) raw

private theorem tile_read {i j : ℕ} (hi : i<27) (hj : j<rowSize i) :
    (box i j).creditAt (expandQuarter (bank (cut (box i j).leftEnd))) (cut (box i j).leftEnd)
        (offset 986) 374 3948 1918 =
      (box i j).creditAt (shortRead (cut (box i j).leftEnd)) (cut (box i j).leftEnd)
        (offset 986) 374 3948 1918 := by
  let tile := box i j
  have valid := box_valid i j
  have route : (cut tile.leftEnd-368)/8<15 := by
    unfold tile cut box leftEnd
    dsimp only
    omega
  have address : rectanglePairAddress (4*(tile.leftEnd-tile.leftStart)) (4*(tile.rightEnd-tile.rightStart))
      (offset 986) (4*tile.leftStart) (4*tile.rightStart)=tile.address (offset 986) := by
    have left := valid.2.1
    have right := valid.2.2.1
    unfold rectanglePairAddress QuarterRectangle.address
    dsimp only [tile] at *
    omega
  unfold QuarterRectangle.creditAt rectanglePairCreditAt
  rw [address, shortRead_correct route (bounds hi hj).2]

private def rowQuote (i : ℕ) : ℕ :=
  ((List.range (rowSize i)).map fun j =>
    let b := box i j
    b.creditAt (shortRead (cut b.leftEnd)) (cut b.leftEnd) (offset 986) 374 3948 1918).sum

private def quotedRows : Array ℕ := #[14837723332, 26790397540, 25622844498, 22802577962, 21760211791, 19215432496, 18288336627, 16002302223, 15181612051, 13138949877, 12416926709, 10604169621, 9973607924, 8378713190, 7833370517, 6445489895, 5979696957, 4789369900, 4398074370, 3396921960, 3075657847, 2256387544, 2001173320, 1357516950, 1164862688, 691513809, 558372472]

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

private theorem all_rows (i : Fin 27) : rowQuote i=quotedRow i := by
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

private theorem quote_eq : (∑ i∈range 27,rowQuote i)=278962214070 := by
  have replace : (∑ i∈range 27,rowQuote i)=∑ i∈range 27,quotedRow i := by
    apply sum_congr rfl
    intro i inside
    exact all_rows ⟨i,mem_range.mp inside⟩
  rw [replace]
  decide +kernel

private theorem credit_eq :
    (∑ b∈tiles,b.creditAt (expandQuarter (bank (cut b.leftEnd))) (cut b.leftEnd)
        (offset 986) 374 3948 1918)=278962214070 := by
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
    (raw : (2:ℕ)^3944≤((n+1)^2-1)^4) :
    (278962214070:ℝ)*1918*halfTableVolume n 374 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund 3948 1918 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have small : 2≤n := (by decide : 2≤2^48).trans hn
  have sound := QuarterRectangle.creditAt_sum_sound theta ratio (offset:=offset 986) (J:=3948)
    (limit:=28913) small hA (by decide : 160≤374) (by decide : 0<1918) (by decide)
    tiles (fun q => expandQuarter (bank q)) cut
    (fun b hb => by
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
      obtain ⟨ir,jr⟩ := mem_sigma.mp ij
      exact ⟨box_valid i j,(bounds (mem_range.mp ir) (mem_range.mp jr)).1,before_cut i j⟩)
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

end OppermannP2.D9Terminal.H986Edge
