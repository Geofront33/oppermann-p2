module

public import LegendreP2.TwelveTables

@[expose] public section

namespace LegendreP2.FiniteSieve

/-- A logarithmic score, number of primes, and an upper fixed-point sum of
their reciprocals. These entries are independent of height and sieve table. -/
structure ReciprocalBin where
  score : ℕ
  count : ℕ
  mass : ℕ
  deriving Repr

def addReciprocal (k r : ℕ) : List ReciprocalBin → List ReciprocalBin
  | [] => [⟨k,1,r⟩]
  | b::bs => if b.score=k then ⟨k,b.count+1,b.mass+r⟩::bs else ⟨k,1,r⟩::b::bs

def reciprocalBins (L z : ℕ) : List (ℕ×ℕ) → List ReciprocalBin
  | [] => []
  | (p,k)::ps =>
    let rest := reciprocalBins L z ps
    if z≤p ∧ 0<p then addReciprocal k (Elementary.up L p) rest else rest

def binCost (t : Table) (Y L : ℕ) (b : ReciprocalBin) :=
  b.count + cap t (b.score+1)*(Y-b.score)*b.mass/(Y*L)

def lumpCost (t : Table) (Y L : ℕ) (bs : List ReciprocalBin) :=
  (bs.map (binCost t Y L)).sum

private theorem one_mark (A Y p L : ℕ) (hp : 0<p) (hY : 0<Y) (hL : 0<L) :
    Elementary.up A (Y*p) ≤ 1+A*(Elementary.up L p)/(Y*L) := by
  have d := Nat.mul_pos hY hp
  have h₁ : Elementary.up A (Y*p) ≤ 1+A/(Y*p) := by
    unfold Elementary.up
    rw [Nat.add_comm 1]
    have le : A+Y*p-1 ≤ A+Y*p := by omega
    exact (Nat.div_le_div_right le).trans_eq (Nat.add_div_right A d)
  apply h₁.trans
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hY hL)).mpr
  apply Nat.le_of_mul_le_mul_right (c:=p) _ hp
  have rr : L ≤ Elementary.up L p*p := by
    rw [Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul hp).mp (le_refl (L ⌈/⌉ p))
  calc
    A/(Y*p)*(Y*L)*p = (A/(Y*p)*(Y*p))*L := by ring
    _ ≤ A*L := Nat.mul_le_mul_right L (Nat.div_mul_le_self A _)
    _ ≤ A*(Elementary.up L p*p) := Nat.mul_le_mul_left A rr
    _ = _ := by ring

private theorem floor_add (x y d : ℕ) (hd : 0<d) : x/d+y/d≤(x+y)/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self x d) (Nat.div_mul_le_self y d)

private theorem add_bound (t : Table) (Y L k r : ℕ) (hY : 0<Y) (hL : 0<L) (bs : List ReciprocalBin) :
    1+cap t (k+1)*(Y-k)*r/(Y*L) + lumpCost t Y L bs ≤ lumpCost t Y L (addReciprocal k r bs) := by
  rcases bs with _|⟨b,bs⟩
  · simp [lumpCost,binCost,addReciprocal]
  · by_cases he : b.score=k
    · have hf := floor_add (cap t (k+1)*(Y-k)*b.mass) (cap t (k+1)*(Y-k)*r) (Y*L) (Nat.mul_pos hY hL)
      rw [addReciprocal,if_pos he]
      simp only [lumpCost,List.map_cons,List.sum_cons,binCost,he,Nat.mul_add]
      omega
    · simp [addReciprocal,he,lumpCost,binCost,Nat.add_assoc]

/-- The compressed mark charge rigorously dominates the exact per-prime
integer ceilings for every row, table and prime cutoff. -/
theorem smallCached_le_lump (t : Table) (Y L z : ℕ) (hY : 0<Y) (hL : 0<L) (scored : List (ℕ×ℕ)) :
    smallCached t Y z scored ≤ lumpCost t Y L (reciprocalBins L z scored) := by
  induction scored with
  | nil => simp [smallCached,lumpCost,reciprocalBins]
  | cons v ps ih =>
    obtain ⟨p,k⟩ := v
    change (if z≤p then directCost t Y p (k+1) k else 0) + smallCached t Y z ps ≤ _
    by_cases hz : z≤p
    · by_cases hp : 0<p
      · rw [if_pos hz,reciprocalBins,if_pos ⟨hz,hp⟩]
        exact (Nat.add_le_add (one_mark _ _ _ _ hp hY hL) ih).trans (add_bound _ _ _ _ _ hY hL _)
      · have eq : p=0 := by omega
        subst p
        simpa [hz,directCost,Elementary.up,reciprocalBins] using ih
    · simpa [hz,reciprocalBins] using ih

def groupedNet (t : Table) (e z L : ℕ) (bs : List ReciprocalBin) :=
  baseCost t e - lumpCost t (Y e) L bs - tailCost t (e-2906) - squareCost Grid.Q z e

def groupChecked (k L : ℕ) (t : Table) (bs : List ReciprocalBin) : Bool :=
  (List.range 854).all fun i =>
    let e := 4096+8*i
    if exponent e=k then decide (0<groupedNet (shiftTable (lastExponent k-e) t) e (2^k) L bs)
    else true

def reciprocalPass : Bool :=
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  let L := 2^70
  (List.range 12).all fun j =>
    let k := 8+j
    let bs := reciprocalBins L (2^k) scored
    groupChecked k L (row (lastExponent k) (autoBins (2^k))) bs

theorem reciprocalPass_sound (hc : reciprocalPass=true) : twelvePass=true := by
  apply List.all_eq_true.mpr
  intro j hj
  let k := 8+j
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  let t := row (lastExponent k) (autoBins (2^k))
  have whole := List.all_eq_true.mp hc j hj
  apply List.all_eq_true.mpr
  intro i hi
  let e:=4096+8*i
  have h := List.all_eq_true.mp whole i hi
  change (if exponent e=k then decide (0<groupedNet (shiftTable (lastExponent k-e) t) e (2^k) (2^70)
    (reciprocalBins (2^70) (2^k) scored)) else true)=true at h
  change (if exponent e=k then decide (0<readNet (shiftTable (lastExponent k-e) t) e (2^k) scored) else true)=true
  by_cases he : exponent e=k
  · rw [if_pos he] at h ⊢
    have hpos := of_decide_eq_true h
    apply decide_eq_true
    let w := shiftTable (lastExponent k-e) t
    have hy : 0<Y e := by dsimp [e,Y]; omega
    have hs := smallCached_le_lump w (Y e) (2^70) (2^k) hy (by decide) scored
    change 0<groupedNet w e (2^k) (2^70) _ at hpos
    change 0<readNet w e (2^k) scored
    unfold groupedNet at hpos
    unfold readNet
    omega
  · simp [he]

set_option exponentiation.threshold 12000 in
theorem all_bands_of_reciprocals {C : ℝ} (hd : Cutpoints.Dusart56 C) (hc : reciprocalPass=true)
    {n : ℕ} (lo : 2^4096≤(n+1)^128) (hi : (n+1)^128≤2^10928) : InSquare n :=
  all_bands_of_twelve hd (reciprocalPass_sound hc) lo hi

end LegendreP2.FiniteSieve
