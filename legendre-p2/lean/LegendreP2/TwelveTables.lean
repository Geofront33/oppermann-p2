module

public import LegendreP2.RowTranslation
public import LegendreP2.FiniteBitmap

@[expose] public section

namespace LegendreP2.FiniteSieve

def lastExponent (k : ℕ) :=
  [4832,5400,5968,6536,7104,7672,8248,8816,9384,9744,10392,10920].getD (k-8) 0

private theorem row_locations : ∀ i : Fin 854, let e:=4096+8*i.val
    8≤exponent e ∧ exponent e<20 ∧ e≤lastExponent (exponent e) := by decide +kernel

def readNet (t : Table) (e z : ℕ) (scored : List (ℕ×ℕ)) :=
  baseCost t e - smallCached t (Y e) z scored - tailCost t (e-2906) - squareCost Grid.Q z e

def rowsPassed (k : ℕ) (t : Table) (scored : List (ℕ×ℕ)) : Bool :=
  (List.range 854).all fun i =>
    let e := 4096+8*i
    if exponent e=k then decide (0<readNet (shiftTable (lastExponent k-e) t) e (2^k) scored)
    else true

/-- The actual finite computation constructs 12 tables, and scores the prime
list once. Each of the 854 integer inequalities still has to pass. -/
def twelvePass : Bool :=
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  (List.range 12).all fun j =>
    let k := 8+j
    rowsPassed k (row (lastExponent k) (autoBins (2^k))) scored

theorem twelvePass_sound (passed12 : twelvePass=true) : bitmapPass=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h₁ := List.mem_range.mp hi
  let e := 4096+8*i
  have loc := row_locations ⟨i,h₁⟩
  change 8≤exponent e ∧ exponent e<20 ∧ e≤lastExponent (exponent e) at loc
  have hindex : exponent e-8<12 := by omega
  have he := List.all_eq_true.mp passed12 (exponent e-8) (List.mem_range.mpr hindex)
  have he' := List.all_eq_true.mp he i hi
  have eqk : 8+(exponent e-8)=exponent e := by omega
  change (if exponent e=8+(exponent e-8) then decide (_ < _) else true)=true at he'
  rw [eqk,if_pos rfl] at he'
  change decide (0<cachedNet e (2^exponent e) _) = true
  have shift := row_eq_shift e (lastExponent (exponent e)-e) (autoBins (2^exponent e))
  rw [show e+(lastExponent (exponent e)-e)=lastExponent (exponent e) by omega] at shift
  apply decide_eq_true
  unfold cachedNet
  dsimp only
  rw [shift]
  exact of_decide_eq_true he'

set_option exponentiation.threshold 12000 in
theorem all_bands_of_twelve {C : ℝ} (hd : Cutpoints.Dusart56 C) (passed12 : twelvePass=true)
    {n : ℕ} (lo : 2^4096≤(n+1)^128) (hi : (n+1)^128≤2^10928) : InSquare n :=
  all_bands_of_bitmap hd (twelvePass_sound passed12) lo hi

end LegendreP2.FiniteSieve
