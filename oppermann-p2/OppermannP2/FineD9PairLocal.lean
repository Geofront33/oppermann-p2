import OppermannP2.D9PairBoxes

/-! Enumerate a fine prime-pair box directly in its sixteen-by-sixteen
score rectangle. The existing physical proof uses the same finite set. -/

namespace OppermannP2.FineD9

open Finset HalfTable

def localFineTiles (width offset z J Y top : ℕ) (bit : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (Ico (max (4*z) (16*bit.1)) (min (4*top) (16*(bit.1+1))) ×ˢ
    Ico (max (4*z) (16*bit.2)) (min (4*Y) (16*(bit.2+1)))).filter (fun i =>
      i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width ∧
      (i.1+1)+(i.2+1) < 4*(J-Y))

theorem localFineTiles_eq (width offset z J Y top : ℕ) (bit : ℕ×ℕ) :
    localFineTiles width offset z J Y top bit = physicalBitTiles width offset z J Y top bit := by
  rcases bit with ⟨p,q⟩
  ext ⟨a,b⟩
  simp only [localFineTiles, physicalBitTiles, physicalTiles, pairTileBit,
    mem_filter, mem_product, mem_Ico, max_le_iff, lt_min_iff, Prod.mk.injEq]
  omega

def localFineWord (width offset z J Y top : ℕ) (bit : ℕ×ℕ) (t : ℕ → Table) : ℕ :=
  ∑ i ∈ localFineTiles width offset z J Y top bit,
    pairCreditWord (t (pairCutoff i.1)) offset z J Y i.1 i.2

theorem localFineWord_eq (width offset z J Y top : ℕ) (bit : ℕ×ℕ) (t : ℕ → Table) :
    localFineWord width offset z J Y top bit t = physicalBitWord width offset z J Y top bit t := by
  rw [localFineWord, physicalBitWord, localFineTiles_eq]

end OppermannP2.FineD9
