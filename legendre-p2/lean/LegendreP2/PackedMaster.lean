module

public import LegendreP2.MasterTable
public import LegendreP2.OffsetTrace

@[expose] public section

namespace LegendreP2.FiniteSieve.Packed

def clippedTable (top : ℕ) (r : Pair) : Table where
  pos s := if s≤top then (asTable r).pos s else 0
  neg s := if s≤top then (asTable r).neg s else 0

private theorem row_from_packed (E : ℕ) (bs : Bins) (ne : bs≠[]) (r : Pair)
    (agree : Agree (E+127+512) (row E bs) r) : row E bs = clippedTable (E+127+512) r := by
  have get (s : ℕ) :
      ((row E bs).pos s,(row E bs).neg s) =
      ((clippedTable (E+127+512) r).pos s,(clippedTable (E+127+512) r).neg s) := by
    by_cases hs : s≤E+127+512
    · simpa [clippedTable,hs,asTable,Pair.atCell,Pair.map,Pair.signed] using agree s hs
    · cases bs with
      | nil => contradiction
      | cons c cs =>
        have less : ¬s<E+127+512+1 := by omega
        rcases c with ⟨v,ps⟩
        simp [row,run,step,less,clippedTable,hs]
  cases ht : row E bs with
  | mk p n =>
    simp only [ht] at get
    exact congrArg₂ Table.mk (funext fun s => (Prod.mk.inj (get s)).1) (funext fun s => (Prod.mk.inj (get s)).2)

private theorem bins_ne (j : Fin 12) : autoBins (2^(8+j.val))≠[] := by
  obtain ⟨xs,hxs⟩ := bins_suffix 2 (2^(8+j.val)) (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hxs]
  intro hn
  have hz := (List.append_eq_nil_iff.mp hn).2
  exact (by decide +kernel : autoBins (2^2)≠[]) hz

/-- Only the twelve designated packed snapshots are needed to check all
readouts; the other 1261 stages can be closed in separate kernel modules. -/
def packedPass (tables : ℕ→Pair) : Bool :=
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  (List.range 12).all fun j =>
    let k:=8+j
    let t:=shiftTable (10920-lastExponent k) (clippedTable (10920+127+512) (tables j))
    groupChecked k (2^70) t (reciprocalBins (2^70) (2^k) scored)

theorem packedPass_sound (tables : ℕ→Pair)
    (known : ∀ j : Fin 12, Agree (10920+127+512) (row 10920 (autoBins (2^(8+j.val)))) (tables j.val))
    (ok : packedPass tables=true) : masterPass=true := by
  apply List.all_eq_true.mpr
  intro j hj
  let i : Fin 12:=⟨j,List.mem_range.mp hj⟩
  let k := 8+j
  have h := List.all_eq_true.mp ok j hj
  have hm := masterRow_eq i
  change masterRow k masterStages = row (lastExponent k) (autoBins (2^k)) at hm
  have hE : lastExponent k≤10920 := by
    have all : ∀ v:Fin 12,lastExponent (8+v.val)≤10920 := by decide +kernel
    exact all i
  have sh := row_eq_shift (lastExponent k) (10920-lastExponent k) (autoBins (2^k))
  rw [show lastExponent k+(10920-lastExponent k)=10920 by omega] at sh
  have mat := row_from_packed 10920 (autoBins (2^k)) (bins_ne i) (tables j) (known i)
  have same := hm.trans (sh.trans (congrArg (shiftTable (10920-lastExponent k)) mat))
  change groupChecked k _ (masterRow k masterStages) _ = true
  rw [same]
  exact h

set_option exponentiation.threshold 12000 in
theorem all_bands_of_packed {C : ℝ} (hd : Cutpoints.Dusart56 C) (tables : ℕ→Pair)
    (known : ∀ j : Fin 12, Agree (10920+127+512) (row 10920 (autoBins (2^(8+j.val)))) (tables j.val))
    (ok : packedPass tables=true) {n : ℕ} (lo : 2^4096≤(n+1)^128) (hi : (n+1)^128≤2^10928) : InSquare n :=
  all_bands_of_master hd (packedPass_sound tables known ok) lo hi

end LegendreP2.FiniteSieve.Packed
