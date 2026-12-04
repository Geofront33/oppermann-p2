import OppermannP2.Analytic.AdaptivePairCandidates
import OppermannP2.Analytic.FirstD9PhysicalRefund

/-! Disjoint collection of the 614 checked candidate refunds and seventeen
physical boxes in the first D9 cell. -/

namespace OppermannP2.AdaptivePairLedger

open Finset LegendreP2
open AdaptivePairCandidates (entry all_checked)
open FineD9 (ledgerBits)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def bit (i : Fin 614) : ℕ × ℕ := ((entry i).p, (entry i).q)

def analyticBoxes := (univ : Finset (Fin 614)).image bit

private def rank (i : ℕ) := (entry i).p*128+(entry i).q

private theorem ascend_range {start count i : ℕ}
    (check : ∀ j : Fin count, rank (start+j.val) < rank (start+j.val+1))
    (lo : start ≤ i) (hi : i < start+count) : rank i < rank (i+1) := by
  simpa only [Nat.add_sub_of_le lo] using check ⟨i-start, by omega⟩

private theorem ascending000 : ∀ j : Fin 40,
    rank (0+j.val) < rank (0+j.val+1) := by decide +kernel
private theorem ascending040 : ∀ j : Fin 40,
    rank (40+j.val) < rank (40+j.val+1) := by decide +kernel
private theorem ascending080 : ∀ j : Fin 40,
    rank (80+j.val) < rank (80+j.val+1) := by decide +kernel
private theorem ascending120 : ∀ j : Fin 40,
    rank (120+j.val) < rank (120+j.val+1) := by decide +kernel
private theorem ascending160 : ∀ j : Fin 40,
    rank (160+j.val) < rank (160+j.val+1) := by decide +kernel
private theorem ascending200 : ∀ j : Fin 40,
    rank (200+j.val) < rank (200+j.val+1) := by decide +kernel
private theorem ascending240 : ∀ j : Fin 40,
    rank (240+j.val) < rank (240+j.val+1) := by decide +kernel
private theorem ascending280 : ∀ j : Fin 40,
    rank (280+j.val) < rank (280+j.val+1) := by decide +kernel
private theorem ascending320 : ∀ j : Fin 40,
    rank (320+j.val) < rank (320+j.val+1) := by decide +kernel
private theorem ascending360 : ∀ j : Fin 40,
    rank (360+j.val) < rank (360+j.val+1) := by decide +kernel
private theorem ascending400 : ∀ j : Fin 40,
    rank (400+j.val) < rank (400+j.val+1) := by decide +kernel
private theorem ascending440 : ∀ j : Fin 40,
    rank (440+j.val) < rank (440+j.val+1) := by decide +kernel
private theorem ascending480 : ∀ j : Fin 40,
    rank (480+j.val) < rank (480+j.val+1) := by decide +kernel
private theorem ascending520 : ∀ j : Fin 40,
    rank (520+j.val) < rank (520+j.val+1) := by decide +kernel
private theorem ascending560 : ∀ j : Fin 40,
    rank (560+j.val) < rank (560+j.val+1) := by decide +kernel
private theorem ascending600 : ∀ j : Fin 13,
    rank (600+j.val) < rank (600+j.val+1) := by decide +kernel

attribute [local irreducible] rank

private theorem rank_next {i : ℕ} (fit : i < 613) : rank i < rank (i+1) := by
  by_cases h40 : i < 40
  · exact ascend_range (i:=i) ascending000 (by omega) h40
  by_cases h80 : i < 80
  · exact ascend_range (i:=i) ascending040 (by omega) h80
  by_cases h120 : i < 120
  · exact ascend_range (i:=i) ascending080 (by omega) h120
  by_cases h160 : i < 160
  · exact ascend_range (i:=i) ascending120 (by omega) h160
  by_cases h200 : i < 200
  · exact ascend_range (i:=i) ascending160 (by omega) h200
  by_cases h240 : i < 240
  · exact ascend_range (i:=i) ascending200 (by omega) h240
  by_cases h280 : i < 280
  · exact ascend_range (i:=i) ascending240 (by omega) h280
  by_cases h320 : i < 320
  · exact ascend_range (i:=i) ascending280 (by omega) h320
  by_cases h360 : i < 360
  · exact ascend_range (i:=i) ascending320 (by omega) h360
  by_cases h400 : i < 400
  · exact ascend_range (i:=i) ascending360 (by omega) h400
  by_cases h440 : i < 440
  · exact ascend_range (i:=i) ascending400 (by omega) h440
  by_cases h480 : i < 480
  · exact ascend_range (i:=i) ascending440 (by omega) h480
  by_cases h520 : i < 520
  · exact ascend_range (i:=i) ascending480 (by omega) h520
  by_cases h560 : i < 560
  · exact ascend_range (i:=i) ascending520 (by omega) h560
  by_cases h600 : i < 600
  · exact ascend_range (i:=i) ascending560 (by omega) h600
  exact ascend_range (i:=i) ascending600 (by omega) fit

private theorem bit_injective : Function.Injective bit := by
  have m : StrictMono (fun i : Fin 614 => rank i.val) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro n
    exact rank_next n.isLt
  intro a b eq
  apply m.injective
  simpa only [rank,bit] using congrArg (fun x : ℕ×ℕ => x.1*128+x.2) eq

def analyticWord (b : ℕ×ℕ) : ℕ := ∑ i ∈ univ with bit i = b, (entry i).refund

theorem analytic_at (i : Fin 614) : analyticWord (bit i) = (entry i).refund := by
  classical
  have e : ({t ∈ (univ : Finset (Fin 614)) | bit t = bit i}) = {i} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun equal => bit_injective equal, congrArg bit⟩
  rw [analyticWord, e, sum_singleton]

theorem analytic_eq_zero {b : ℕ×ℕ} (outside : b ∉ analyticBoxes) : analyticWord b = 0 := by
  classical
  unfold analyticWord
  apply sum_eq_zero
  intro i hi
  exact (outside (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)).elim

noncomputable def physicalBoxes : Finset (ℕ×ℕ) :=
  (Icc 47 62).image (fun i => (i,i)) ∪ {(62,63)}

theorem disjoint_boxes : Disjoint analyticBoxes physicalBoxes := by
  classical
  apply disjoint_left.mpr
  rintro b hA hP
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  have ok := all_checked i.isLt
  rcases mem_union.mp hP with h | h
  · obtain ⟨p,_,eq⟩ := mem_image.mp h
    have p1 := congrArg Prod.fst eq
    have p2 := congrArg Prod.snd eq
    exact (Nat.ne_of_lt ok.2.2.1) (p1.symm.trans p2)
  · have p := congrArg Prod.fst (mem_singleton.mp h)
    change (entry i).p = 62 at p
    have up := ok.2.1
    omega

theorem analytic_in_ledger : analyticBoxes ⊆ ledgerBits 1957 955 := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  have ok := all_checked i.isLt
  change bit i ∈ range 251 ×ˢ range 251
  exact mem_product.mpr ⟨mem_range.mpr (by have h := ok.2.1; change (entry i).p < 251; omega),
    mem_range.mpr (by have h := ok.2.2.2.1; change (entry i).q < 251; omega)⟩

theorem physical_in_ledger : physicalBoxes ⊆ ledgerBits 1957 955 := by
  intro b hb
  change b ∈ range 251 ×ˢ range 251
  rcases mem_union.mp hb with h | h
  · obtain ⟨p,inRange,rfl⟩ := mem_image.mp h
    have up := (mem_Icc.mp inRange).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · rw [mem_singleton.mp h]
    exact mem_product.mpr ⟨mem_range.mpr (by decide),mem_range.mpr (by decide)⟩

private def analyticChunk (start stop : ℕ) := ∑ i ∈ Ico start stop, (entry i).refund

private theorem append_analytic {start mid stop x y : ℕ}
    (h₁ : start ≤ mid) (h₂ : mid ≤ stop)
    (first : analyticChunk start mid = x) (last : analyticChunk mid stop = y) :
    analyticChunk start stop = x+y := by
  rw [← first,← last]
  exact (sum_Ico_consecutive (fun i => (entry i).refund) h₁ h₂).symm

private theorem analytic000 : analyticChunk 0 50 = 27282490099 := by
  decide +kernel
private theorem analytic050 : analyticChunk 50 100 = 43749488955 := by
  decide +kernel
private theorem analytic100 : analyticChunk 100 150 = 37845486179 := by
  decide +kernel
private theorem analytic150 : analyticChunk 150 200 = 32776680798 := by
  decide +kernel
private theorem analytic200 : analyticChunk 200 250 = 30873799013 := by
  decide +kernel
private theorem analytic250 : analyticChunk 250 300 = 29095826254 := by
  decide +kernel
private theorem analytic300 : analyticChunk 300 350 = 28294577937 := by
  decide +kernel
private theorem analytic350 : analyticChunk 350 400 = 25285132532 := by
  decide +kernel
private theorem analytic400 : analyticChunk 400 450 = 21172441965 := by
  decide +kernel
private theorem analytic450 : analyticChunk 450 500 = 15983209572 := by
  decide +kernel
private theorem analytic500 : analyticChunk 500 550 = 15857142754 := by
  decide +kernel
private theorem analytic550 : analyticChunk 550 600 = 10472223339 := by
  decide +kernel
private theorem analytic600 : analyticChunk 600 614 = 2016903994 := by
  decide +kernel

theorem analytic_sum : ∑ b ∈ analyticBoxes, analyticWord b = 320705403391 := by
  rw [analyticBoxes, sum_image bit_injective.injOn]
  rw [sum_congr rfl (fun i _ => analytic_at i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => (entry j).refund), ← Nat.Ico_zero_eq_range]
  have base := analytic000
  have through100 : analyticChunk 0 100 = 71031979054 :=
    append_analytic (by decide) (by decide) base analytic050
  have through150 : analyticChunk 0 150 = 108877465233 :=
    append_analytic (by decide) (by decide) through100 analytic100
  have through200 : analyticChunk 0 200 = 141654146031 :=
    append_analytic (by decide) (by decide) through150 analytic150
  have through250 : analyticChunk 0 250 = 172527945044 :=
    append_analytic (by decide) (by decide) through200 analytic200
  have through300 : analyticChunk 0 300 = 201623771298 :=
    append_analytic (by decide) (by decide) through250 analytic250
  have through350 : analyticChunk 0 350 = 229918349235 :=
    append_analytic (by decide) (by decide) through300 analytic300
  have through400 : analyticChunk 0 400 = 255203481767 :=
    append_analytic (by decide) (by decide) through350 analytic350
  have through450 : analyticChunk 0 450 = 276375923732 :=
    append_analytic (by decide) (by decide) through400 analytic400
  have through500 : analyticChunk 0 500 = 292359133304 :=
    append_analytic (by decide) (by decide) through450 analytic450
  have through550 : analyticChunk 0 550 = 308216276058 :=
    append_analytic (by decide) (by decide) through500 analytic500
  have through600 : analyticChunk 0 600 = 318688499397 :=
    append_analytic (by decide) (by decide) through550 analytic550
  have through614 : analyticChunk 0 614 = 320705403391 :=
    append_analytic (by decide) (by decide) through600 analytic600
  exact through614

open FirstD9PhysicalRefund (boxWord)

private theorem physical47 : boxWord 47 47 = 272202491 := rfl
private theorem physical48 : boxWord 48 48 = 1011484629 := rfl
private theorem physical49 : boxWord 49 49 = 908365821 := rfl
private theorem physical50 : boxWord 50 50 = 812102168 := rfl
private theorem physical51 : boxWord 51 51 = 721819808 := rfl
private theorem physical52 : boxWord 52 52 = 636956327 := rfl
private theorem physical53 : boxWord 53 53 = 556969586 := rfl
private theorem physical54 : boxWord 54 54 = 481589716 := rfl
private theorem physical55 : boxWord 55 55 = 410283179 := rfl
private theorem physical56 : boxWord 56 56 = 342648395 := rfl
private theorem physical57 : boxWord 57 57 = 278420141 := rfl
private theorem physical58 : boxWord 58 58 = 217578581 := rfl
private theorem physical59 : boxWord 59 59 = 159680817 := rfl
private theorem physical60 : boxWord 60 60 = 104173013 := rfl
private theorem physical61 : boxWord 61 61 = 50794004 := rfl
private theorem physical62 : boxWord 62 62 = 3981806 := rfl
private theorem physicalLast : boxWord 62 63 = 212666 := rfl

private def physicalData (p : ℕ) : ℕ :=
  (#[272202491, 1011484629, 908365821, 812102168, 721819808, 636956327, 556969586, 481589716,
     410283179, 342648395, 278420141, 217578581, 159680817, 104173013, 50794004, 3981806] : Array ℕ)[p-47]?.getD 0

private theorem physical_row {p : ℕ} (mem : p ∈ Icc 47 62) : boxWord p p = physicalData p := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  interval_cases p
  · exact physical47
  · exact physical48
  · exact physical49
  · exact physical50
  · exact physical51
  · exact physical52
  · exact physical53
  · exact physical54
  · exact physical55
  · exact physical56
  · exact physical57
  · exact physical58
  · exact physical59
  · exact physical60
  · exact physical61
  · exact physical62

private theorem sum_on_physical (f : ℕ → ℕ → ℕ) :
    (∑ b ∈ physicalBoxes, f b.1 b.2) = (∑ p ∈ Icc 47 62, f p p) + f 62 63 := by
  unfold physicalBoxes
  rw [sum_union (disjoint_singleton_right.mpr (by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have a := congrArg Prod.fst hi
    have b := congrArg Prod.snd hi
    simp only at a b
    omega)), sum_singleton, sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]

private theorem physicalDataSum : (∑ p ∈ Icc 47 62, physicalData p) + 212666 = 6969263148 := by
  decide +kernel

theorem physical_sum : ∑ b ∈ physicalBoxes, boxWord b.1 b.2 = 6969263148 :=
  (sum_on_physical boxWord).trans
    ((congrArg₂ (·+·) (sum_congr rfl (fun _ h => physical_row h)) physicalLast).trans physicalDataSum)

end OppermannP2.AdaptivePairLedger
