import OppermannP2.Analytic.D9CoarseScaled956Wide
import OppermannP2.Analytic.D9FineRefund971

/-! The edge cell reweights H956Wide while keeping its rectangle certificates. -/

namespace OppermannP2.D9Terminal.H971Edge

open Finset FineD9
open SievePointwise (dyadicSquareDebit)
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff374 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open LegendreP2.Rosser.Groups.VectorWords (Words)
open H956Wide (level runReceipts runChecked_of_mem physicalProfile physical physical_support
  profile_level_fit snapshot snapshot_checked level_fit)
open private upper374 from OppermannP2.Analytic.D9TerminalNumbers956Wide
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

def anchor : Anchor := ⟨956,374,1898⟩

private def anchoredSpace (i : ℕ) : ℕ := RunReceipt.spatialWord anchor i (runReceipts i)

noncomputable def space (i : ℕ) : ℕ := productWord (heightWord 15) (anchoredSpace i)

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 374 1898 (level i) i

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper374⟩ 374 1898 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Finset.Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper374 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper374⟩ 374 1898 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private def anchoredSpaceGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map anchoredSpace).sum

private theorem anchoredSpaceGroup_eq (start count : ℕ) :
    (∑ i∈Finset.Ico start (start+count),anchoredSpace i)=anchoredSpaceGroup start count := by
  simp only [anchoredSpaceGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_group {word : ℕ→ℕ} (start count : ℕ) {a b : ℕ}
    (prior : (∑ i∈Finset.Ico 93 start,word i)=a) (room : 93 ≤ start)
    (chunk : (∑ i∈Finset.Ico start (start+count),word i)=b) :
    (∑ i∈Finset.Ico 93 (start+count),word i)=a+b := by
  rw [←sum_Ico_consecutive word room (Nat.le_add_right _ _),prior,chunk]

private theorem harmonicChunk0 : harmonicGroup 93 32=1985747928942 := by
  decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Finset.Ico 93 125,harmonic i)=1985747928942 :=
  (harmonicGroup_eq 93 32).trans harmonicChunk0

private theorem harmonicChunk1 : harmonicGroup 125 32=1429135636121 := by
  decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Finset.Ico 93 157,harmonic i)=3414883565063 :=
  append_group 125 32 harmonicPrefix0 (by decide)
    ((harmonicGroup_eq 125 32).trans harmonicChunk1)

private theorem harmonicChunk2 : harmonicGroup 157 32=1067350764011 := by
  decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Finset.Ico 93 189,harmonic i)=4482234329074 :=
  append_group 157 32 harmonicPrefix1 (by decide)
    ((harmonicGroup_eq 157 32).trans harmonicChunk2)

private theorem harmonicChunk3 : harmonicGroup 189 32=836835808119 := by
  decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Finset.Ico 93 221,harmonic i)=5319070137193 :=
  append_group 189 32 harmonicPrefix2 (by decide)
    ((harmonicGroup_eq 189 32).trans harmonicChunk3)

private theorem harmonicChunk4 : harmonicGroup 221 32=696082051636 := by
  decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Finset.Ico 93 253,harmonic i)=6015152188829 :=
  append_group 221 32 harmonicPrefix3 (by decide)
    ((harmonicGroup_eq 221 32).trans harmonicChunk4)

private theorem harmonicChunk5 : harmonicGroup 253 32=602550183407 := by
  decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Finset.Ico 93 285,harmonic i)=6617702372236 :=
  append_group 253 32 harmonicPrefix4 (by decide)
    ((harmonicGroup_eq 253 32).trans harmonicChunk5)

private theorem harmonicChunk6 : harmonicGroup 285 32=507499107595 := by
  decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Finset.Ico 93 317,harmonic i)=7125201479831 :=
  append_group 285 32 harmonicPrefix5 (by decide)
    ((harmonicGroup_eq 285 32).trans harmonicChunk6)

private theorem harmonicChunk7 : harmonicGroup 317 32=421437373724 := by
  decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Finset.Ico 93 349,harmonic i)=7546638853555 :=
  append_group 317 32 harmonicPrefix6 (by decide)
    ((harmonicGroup_eq 317 32).trans harmonicChunk7)

private theorem harmonicChunk8 : harmonicGroup 349 32=339429221112 := by
  decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Finset.Ico 93 381,harmonic i)=7886068074667 :=
  append_group 349 32 harmonicPrefix7 (by decide)
    ((harmonicGroup_eq 349 32).trans harmonicChunk8)

private theorem harmonicChunk9 : harmonicGroup 381 32=276109393493 := by
  decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Finset.Ico 93 413,harmonic i)=8162177468160 :=
  append_group 381 32 harmonicPrefix8 (by decide)
    ((harmonicGroup_eq 381 32).trans harmonicChunk9)

private theorem harmonicChunk10 : harmonicGroup 413 32=268069041461 := by
  decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Finset.Ico 93 445,harmonic i)=8430246509621 :=
  append_group 413 32 harmonicPrefix9 (by decide)
    ((harmonicGroup_eq 413 32).trans harmonicChunk10)

private theorem harmonicChunk11 : harmonicGroup 445 6=50981825052 := by
  decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Finset.Ico 93 451,harmonic i)=8481228334673 :=
  append_group 445 6 harmonicPrefix10 (by decide)
    ((harmonicGroup_eq 445 6).trans harmonicChunk11)

private theorem harmonic_exact : (∑ i∈Finset.Ico 93 451,harmonic i)=8481228334673 :=
  harmonicPrefix11

private theorem anchoredSpaceChunk0 : anchoredSpaceGroup 93 32=2787471117 := by
  decide +kernel

private theorem anchoredSpacePrefix0 : (∑ i∈Finset.Ico 93 125,anchoredSpace i)=2787471117 :=
  (anchoredSpaceGroup_eq 93 32).trans anchoredSpaceChunk0

private theorem anchoredSpaceChunk1 : anchoredSpaceGroup 125 32=3199333969 := by
  decide +kernel

private theorem anchoredSpacePrefix1 : (∑ i∈Finset.Ico 93 157,anchoredSpace i)=5986805086 :=
  append_group 125 32 anchoredSpacePrefix0 (by decide)
    ((anchoredSpaceGroup_eq 125 32).trans anchoredSpaceChunk1)

private theorem anchoredSpaceChunk2 : anchoredSpaceGroup 157 32=7156625854 := by
  decide +kernel

private theorem anchoredSpacePrefix2 : (∑ i∈Finset.Ico 93 189,anchoredSpace i)=13143430940 :=
  append_group 157 32 anchoredSpacePrefix1 (by decide)
    ((anchoredSpaceGroup_eq 157 32).trans anchoredSpaceChunk2)

private theorem anchoredSpaceChunk3 : anchoredSpaceGroup 189 32=12081405861 := by
  decide +kernel

private theorem anchoredSpacePrefix3 : (∑ i∈Finset.Ico 93 221,anchoredSpace i)=25224836801 :=
  append_group 189 32 anchoredSpacePrefix2 (by decide)
    ((anchoredSpaceGroup_eq 189 32).trans anchoredSpaceChunk3)

private theorem anchoredSpaceChunk4 : anchoredSpaceGroup 221 32=20014360231 := by
  decide +kernel

private theorem anchoredSpacePrefix4 : (∑ i∈Finset.Ico 93 253,anchoredSpace i)=45239197032 :=
  append_group 221 32 anchoredSpacePrefix3 (by decide)
    ((anchoredSpaceGroup_eq 221 32).trans anchoredSpaceChunk4)

private theorem anchoredSpaceChunk5 : anchoredSpaceGroup 253 32=20799013478 := by
  decide +kernel

private theorem anchoredSpacePrefix5 : (∑ i∈Finset.Ico 93 285,anchoredSpace i)=66038210510 :=
  append_group 253 32 anchoredSpacePrefix4 (by decide)
    ((anchoredSpaceGroup_eq 253 32).trans anchoredSpaceChunk5)

private theorem anchoredSpaceChunk6 : anchoredSpaceGroup 285 32=16118974596 := by
  decide +kernel

private theorem anchoredSpacePrefix6 : (∑ i∈Finset.Ico 93 317,anchoredSpace i)=82157185106 :=
  append_group 285 32 anchoredSpacePrefix5 (by decide)
    ((anchoredSpaceGroup_eq 285 32).trans anchoredSpaceChunk6)

private theorem anchoredSpaceChunk7 : anchoredSpaceGroup 317 32=15181589889 := by
  decide +kernel

private theorem anchoredSpacePrefix7 : (∑ i∈Finset.Ico 93 349,anchoredSpace i)=97338774995 :=
  append_group 317 32 anchoredSpacePrefix6 (by decide)
    ((anchoredSpaceGroup_eq 317 32).trans anchoredSpaceChunk7)

private theorem anchoredSpaceChunk8 : anchoredSpaceGroup 349 32=17460754430 := by
  decide +kernel

private theorem anchoredSpacePrefix8 : (∑ i∈Finset.Ico 93 381,anchoredSpace i)=114799529425 :=
  append_group 349 32 anchoredSpacePrefix7 (by decide)
    ((anchoredSpaceGroup_eq 349 32).trans anchoredSpaceChunk8)

private theorem anchoredSpaceChunk9 : anchoredSpaceGroup 381 32=26041949826 := by
  decide +kernel

private theorem anchoredSpacePrefix9 : (∑ i∈Finset.Ico 93 413,anchoredSpace i)=140841479251 :=
  append_group 381 32 anchoredSpacePrefix8 (by decide)
    ((anchoredSpaceGroup_eq 381 32).trans anchoredSpaceChunk9)

private theorem anchoredSpaceChunk10 : anchoredSpaceGroup 413 32=47684961409 := by
  decide +kernel

private theorem anchoredSpacePrefix10 : (∑ i∈Finset.Ico 93 445,anchoredSpace i)=188526440660 :=
  append_group 413 32 anchoredSpacePrefix9 (by decide)
    ((anchoredSpaceGroup_eq 413 32).trans anchoredSpaceChunk10)

private theorem anchoredSpaceChunk11 : anchoredSpaceGroup 445 6=17648249046 := by
  decide +kernel

private theorem anchoredSpacePrefix11 : (∑ i∈Finset.Ico 93 451,anchoredSpace i)=206174689706 :=
  append_group 445 6 anchoredSpacePrefix10 (by decide)
    ((anchoredSpaceGroup_eq 445 6).trans anchoredSpaceChunk11)

private theorem anchoredSpace_exact : (∑ i∈Finset.Ico 93 451,anchoredSpace i)=206174689706 :=
  anchoredSpacePrefix11

theorem space_total : (∑ i∈Finset.Ico 93 451,space i) ≤ 4177742433 := by
  exact (sum_height_words_le (Ico 93 451) anchoredSpace anchoredSpace_exact.le).trans
    (by decide +kernel)

theorem space_sound {n A i : ℕ} (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^3884 ≤ (n^2+2*n)^4) (hi : i∈Finset.Ico 93 451) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1898)| ≤ value (space i)*halfTableVolume n 374 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  have live : i∈anchor.bits := by
    change i∈Finset.Ico 93 454
    obtain ⟨lower,upper⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨lower,by omega⟩
  apply RunReceipt.spatialWord_sound_height (anchor:=anchor) (H:=971)
    Registry956Wide.checked Registry956Wide.lookup physicalProfile accepted.2 theta
    (by decide) live accepted.1 hn side (by decide) score
  intro r hr
  have levelLarge : 9 ≤ level i := accepted.1
  have within : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide) within (by omega : level i ≤ 4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))

private def roughTape : ℕ := packedLowerTail% physical,5278
private def markedTape : ℕ := packedUpperTail% physical,7083
private def rough : ℕ := roughRead roughTape 5278 971
private def marked : ℕ := topRead markedTape 7083 971 1898 451

private theorem rough_checked : scale-expandQuarter physical false (offset 971)=rough :=
  rough_eq (by rfl) (by decide)

private theorem marked_checked :
    ((∑ i∈Finset.Ico (451:ℕ) 475,markedBitWords (expandQuarter physical) (offset 971) 374 1898 i):ℕ) ≤ marked :=
  top_le (h:=971) (z:=374) (Y:=1898) (split:=451) (start:=7083) (by rfl) (by decide) (by decide)

theorem margin_exact :
    (((rough*initialWord 3888 1898/scale:ℕ):ℤ) -
      ((8481228334673+4177742433+marked:ℕ):ℤ)-((1:ℕ):ℤ)+((242595130777:ℕ):ℤ))=799406822 := by
  decide +kernel

theorem verified {n : ℕ} (lo : 2^971 ≤ (n+1)^2-1) (hi : (n+1)^2-1<2^972) : HoldsAt n := by
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 971).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have hn : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans large
  have raw : (2:ℕ)^3884 ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ 971).mpr lo
  have lower : 2^3884 ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4 ≤ 2^3888 := by
    rw [←window_x,show (3888:ℕ)=972*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=3884)
    (J:=3888) (z:=374) (Y:=1898) («width»:=28913) (offset:=offset 971) (split:=451)
    (F:=242595130777) (B:=rough) (H:=8481228334673) (S:=4177742433) (T:=marked)
    theta hn (by decide) (by decide) lower upper (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=3884) large (by decide) raw) ?_ ?_
    rough_checked.ge harmonic_exact.le space_total marked_checked ?_
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1898-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (space_sound hn side lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1 ≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left raw
  · have square : dyadicSquareDebit 3884 374 scale ≤ 1 := by decide +kernel
    have positive : (0:ℤ) <
        ((rough*initialWord 3888 1898/scale:ℕ):ℤ) -
          ((8481228334673+4177742433+marked:ℕ):ℤ)-((1:ℕ):ℤ)+((242595130777:ℕ):ℤ) := by
      rw [margin_exact]
      decide
    omega

#print axioms margin_exact
#print axioms verified

end OppermannP2.D9Terminal.H971Edge
