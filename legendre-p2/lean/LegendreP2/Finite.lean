module

public import LegendreP2.Definitions
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorial.Basic
public import Lean.Elab.Term
public import Mathlib.Tactic.Ring
public meta import Mathlib.Data.Nat.Prime.Defs
public meta import Mathlib.Data.Nat.Factorial.Basic
public meta import Mathlib.Data.Int.GCD

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteCheck

private def cutoff (p : ℕ) : ℕ :=
  if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15 else if p < 65536 then 255 else if p < 1048576 then 1023 else 4095

/-- Keeping these factorials closed lets the witness search share them. -/
private def factorialBound (p : ℕ) : ℕ :=
  if p < 4 then 1 else if p < 16 then 6 else if p < 256 then Nat.factorial 15
  else if p < 65536 then Nat.factorial 255 else if p < 1048576 then Nat.factorial 1023
  else Nat.factorial 4095

private theorem factorialBound_eq (p : ℕ) : factorialBound p = (cutoff p).factorial := by
  unfold factorialBound cutoff
  split_ifs <;> rfl

/-- The inverse certifies coprimality with every possible small divisor. -/
private def checkPrime (p inverse : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < (cutoff p + 1)^2 ∧ (factorialBound p * inverse) % p = 1)

private theorem checkPrime_sound {p inv : ℕ} (h : checkPrime p inv = true) : p.Prime := by
  obtain ⟨hp, hbound, hinv⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d h2 hroot hd
  have hs := Nat.sqrt_lt'.mpr hbound
  have hfact : d ∣ (cutoff p).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hone := (Nat.dvd_mod_iff hd).mpr (Nat.dvd_mul_right_of_dvd hfact inv)
  rw [← factorialBound_eq p, hinv] at hone
  have := Nat.dvd_one.mp hone
  omega

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)

private def checkRow (n : ℕ) (row : Row) : Bool :=
  let (p, u) := row.1
  let (q, v) := row.2
  decide (n^2 < p*q ∧ p*q < (n+1)^2) && checkPrime p u && checkPrime q v

private theorem checkRow_sound {n : ℕ} {r : Row} (h : checkRow n r = true) : InSquare n := by
  obtain ⟨⟨p,u⟩,q,v⟩ := r
  obtain ⟨ha, hq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hab, hp⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hl, hu⟩ := of_decide_eq_true hab
  exact ⟨p*q, hl, hu, Or.inr ⟨p, q, checkPrime_sound hp, checkPrime_sound hq, rfl⟩⟩

private def checkTable (n : ℕ) : ℕ → List Row → Bool
  | 0, _ => true
  | _+1, [] => false
  | k+1, r::rs => checkRow n r && checkTable (n+1) k rs

private def Region (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n < hi → InSquare n

private theorem table_sound {lo k : ℕ} {rs : List Row} (h : checkTable lo k rs = true) :
    Region lo (lo+k) := by
  induction k generalizing lo rs with
  | zero => intro n hn hlt; omega
  | succ k ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨hrow, htail⟩ := Bool.and_eq_true_iff.mp h
      intro n hl hr
      by_cases heq : n = lo
      · subst n; exact checkRow_sound hrow
      · exact ih htail n (by omega) (by omega)

private def findRow (n : ℕ) : Option Row := Id.run do
  for i in [:n-1] do
    let p := n-i
    if p.minFac == p then
      let lo := n*n / p + 1
      let hi := ((n+1)^2-1) / p
      for j in [lo:hi+1] do
        if j.minFac == j then
          let inv := fun z => (Nat.gcdA (factorialBound z) z % (z : ℤ)).toNat
          return some ((p, inv p), (j, inv j))
  return none

open Lean Elab Term in
elab "squareRows% " lo:num count:num : term => do
  let mut rs : Array Row := #[]
  for i in [:count.getNat] do
    let n := lo.getNat + i
    let some r := findRow n | throwError "no pair found for {n}"
    rs := rs.push r
  return toExpr rs.toList

/-- The promised next prime for each integer query in a half-open window. -/
def PrimeWindow (lo hi gap : ℕ) : Prop :=
  ∀ t, lo ≤ t → t < hi → ∃ q, q.Prime ∧ t < q ∧ q ≤ t+gap

private def windowCheck (hi gap lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi ≤ lo)
  | (q,i) :: rs => decide (lo < q ∧ q ≤ lo + gap) && checkPrime q i && windowCheck hi gap q rs

private theorem window_sound {lo hi gap : ℕ} {rs : List (ℕ × ℕ)}
    (h : windowCheck hi gap lo rs = true) : PrimeWindow lo hi gap := by
  induction rs generalizing lo with
  | nil =>
    have hh : hi ≤ lo := of_decide_eq_true h
    intro t h1 h2; omega
  | cons r rs ih =>
    obtain ⟨q,i⟩ := r
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨_, hup⟩ := of_decide_eq_true hc
    intro t hlt hhi
    by_cases ht : t < q
    · exact ⟨q, checkPrime_sound hd, ht, by omega⟩
    · exact ih hb t (by omega) hhi

private theorem join_windows {lo hi gap : ℕ} (mid : ℕ)
    (hl : PrimeWindow lo mid gap) (hr : PrimeWindow mid hi gap) : PrimeWindow lo hi gap := by
  intro t hlo hhi
  by_cases h : t < mid
  · exact hl t hlo h
  · exact hr t (by omega) hhi

/-- A fixed prime times a prime supplied by one gap estimate. -/
theorem inSquare_of_primeWindow {n p lo hi gap : ℕ}
    (hp : p.Prime) (hw : PrimeWindow lo hi gap)
    (hl : lo*p ≤ n^2) (hu : n^2 < hi*p) (hs : gap*p < 2*n+1) : InSquare n := by
  obtain ⟨q,hq,h₁,h₂⟩ := hw (n^2/p) ((Nat.le_div_iff_mul_le hp.pos).mpr hl)
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr hu)
  refine ⟨q*p, (Nat.div_lt_iff_lt_mul hp.pos).mp h₁, ?_, Or.inr ⟨q,p,hq,hp,rfl⟩⟩
  calc
    q*p ≤ (n^2/p+gap)*p := Nat.mul_le_mul_right p h₂
    _ = (n^2/p)*p+gap*p := Nat.add_mul ..
    _ ≤ n^2+gap*p := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ < n^2+(2*n+1) := Nat.add_lt_add_left hs _
    _ = (n+1)^2 := by ring

/-- Use one prime from the global window to land a second query in a local window. -/
theorem inSquare_of_two_primeWindows {n H G a b step : ℕ}
    (hg : PrimeWindow 0 H G) (hl : PrimeWindow a b step)
    (ha : 0 < a) (hb : 0 < b) (hh : n^2 / b < H)
    (hw : n^2/b + G ≤ n^2/a) (hs : step*(n^2/a) < 2*n+1) : InSquare n := by
  obtain ⟨p,hp,h₁,h₂⟩ := hg (n^2/b) (Nat.zero_le _) hh
  have hpa := h₂.trans hw
  apply inSquare_of_primeWindow hp hl
  · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hpa
  · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hb).mp h₁
  · exact (Nat.mul_le_mul_left step hpa).trans_lt hs

/-- Product-window geometry on a whole dyadic band. All numerical assumptions
are endpoint comparisons on integers. -/
theorem dyadic_of_primeWindows {N H G step b : ℕ} (hg : PrimeWindow 0 H G)
    (hl : PrimeWindow (step*N) b step) (hN : 0 < N) (ht : 0 < step)
    (hab : step*N ≤ b) (hmax : (2*N)^2 < H*b)
    (hwidth : G*(step*N)*b ≤ N^2*(b-step*N))
    (n : ℕ) (hlo : N ≤ n) (hhi : n ≤ 2*N) : InSquare n := by
  let a := step*N
  have ha : 0 < a := Nat.mul_pos ht hN
  have hb : 0 < b := ha.trans_le hab
  apply inSquare_of_two_primeWindows hg hl ha hb
  · exact (Nat.div_lt_iff_lt_mul hb).mpr ((Nat.pow_le_pow_left hhi 2).trans_lt hmax)
  · apply (Nat.le_div_iff_mul_le ha).mpr
    apply Nat.le_of_mul_le_mul_right (c := b) (hc := hb)
    have h₁ := Nat.mul_le_mul_right a (Nat.div_mul_le_self (n^2) b)
    have h₂ : G*a*b ≤ n^2*(b-a) :=
      hwidth.trans (Nat.mul_le_mul_right (b-a) (Nat.pow_le_pow_left hlo 2))
    calc
      (n^2/b + G)*a*b = ((n^2/b)*b)*a + G*a*b := by ring
      _ ≤ n^2*a + n^2*(b-a) := Nat.add_le_add h₁ h₂
      _ = n^2 * b := by rw [← Nat.mul_add, Nat.add_sub_of_le hab]
  · have h₂ : n^2 ≤ 2*n*N := by
      simpa [pow_two, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
        (Nat.mul_le_mul_left n hhi)
    have hprod : step*(n^2/a)*N ≤ 2*n*N := by
      calc
        step*(n^2/a)*N = (n^2/a)*a := by dsimp [a]; ring
        _ ≤ n^2 := Nat.div_mul_le_self .. 
        _ ≤ 2*n*N := h₂
    exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right hprod hN)

/- Only the search runs in the elaborator. The expression it returns contains
literal primes and inverses; each list is checked again by the Lean kernel. -/
open Lean Elab Term in
elab "windowRows% " start:num stop:num gap:num : term => do
  let mut rs : Array (ℕ × ℕ) := #[]
  let mut x := start.getNat
  let h := stop.getNat
  let g := gap.getNat
  for _ in [:h-x+1] do
    if x ≥ h then break
    let q := ((List.range g).map fun d => x+g-d).find? (fun p => p ≥ 2 && p.minFac == p)
    let some q := q | throwError "prime gap exceeds {g} at {x}"
    rs := rs.push (q, (Nat.gcdA (factorialBound q) q % (q : ℤ)).toNat)
    x := q
  return toExpr rs.toList

open Lean in
private partial def windowProof (lo hi g : ℕ) : MacroM (TSyntax `term) := do
  let a := Syntax.mkNumLit (toString lo)
  let b := Syntax.mkNumLit (toString hi)
  let k := Syntax.mkNumLit (toString g)
  if hi ≤ lo + 20000 then
    `(@window_sound $a $b $k (windowRows% $a $b $k) (by decide +kernel))
  else
    let mid := (lo+hi)/2
    let m := quote mid
    `(join_windows $m $(← windowProof lo mid g) $(← windowProof mid hi g))

macro "proveWindow% " a:num b:num g:num : term => windowProof a.getNat b.getNat g.getNat

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem million_window : PrimeWindow 0 1000000 160 := proveWindow% 0 1000000 160

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small : Region 2 161 :=
  @table_sound 2 159 (squareRows% 2 159) (by decide +kernel)

private theorem fixed_region (p lo hi : ℕ) (hp : p.Prime)
    (hl : 160*p < 2*lo+1) (hu : hi^2 < 1000000*p)
    (n : ℕ) (h₁ : lo ≤ n) (h₂ : n ≤ hi) : InSquare n := by
  apply inSquare_of_primeWindow hp million_window (by simp)
  · exact (Nat.pow_le_pow_left h₂ 2).trans_lt hu
  · omega

theorem first_10000 (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 10000) : InSquare n := by
  by_cases h1 : n = 1
  · subst n; exact ⟨2, by decide, by decide, Or.inl Nat.prime_two⟩
  by_cases h2 : n ≤ 160
  · exact small n (by omega) (by omega)
  by_cases h3 : n ≤ 1300
  · exact fixed_region 2 161 1300 Nat.prime_two (by decide) (by decide) n (by omega) h3
  by_cases h4 : n ≤ 3000
  · exact fixed_region 13 1301 3000 (by decide +kernel) (by decide) (by decide) n (by omega) h4
  by_cases h5 : n ≤ 5500
  · exact fixed_region 37 3001 5500 (by decide +kernel) (by decide) (by decide) n (by omega) h5
  by_cases h6 : n ≤ 8000
  · exact fixed_region 67 5501 8000 (by decide +kernel) (by decide) (by decide) n (by omega) h6
  by_cases h7 : n ≤ 9500
  · exact fixed_region 97 8001 9500 (by decide +kernel) (by decide) (by decide) n (by omega) h7
  exact fixed_region 113 9501 10000 (by decide +kernel) (by decide) (by decide) n (by omega) h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem band_one (n : ℕ) (lo : 10000 ≤ n) (hi : n ≤ 20000) : InSquare n :=
  dyadic_of_primeWindows (N := 10000) (H := 256) (G := 14) (step := 200) (b := 2800000)
    (proveWindow% 0 256 14) (proveWindow% 2000000 2800000 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) n lo hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem band_two (n : ℕ) (lo : 20000 ≤ n) (hi : n ≤ 40000) : InSquare n :=
  dyadic_of_primeWindows (N := 20000) (H := 512) (G := 14) (step := 200) (b := 4700000)
    (proveWindow% 0 512 14) (proveWindow% 4000000 4700000 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) n lo hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem band_three (n : ℕ) (lo : 40000 ≤ n) (hi : n ≤ 80000) : InSquare n :=
  dyadic_of_primeWindows (N := 40000) (H := 1024) (G := 20) (step := 200) (b := 8900000)
    (proveWindow% 0 1024 20) (proveWindow% 8000000 8900000 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) n lo hi

theorem first_80000 (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 80000) : InSquare n := by
  by_cases h₁ : n ≤ 10000
  · exact first_10000 n h h₁
  by_cases h₂ : n ≤ 20000
  · exact band_one n (by omega) h₂
  by_cases h₃ : n ≤ 40000
  · exact band_two n (by omega) h₃
  exact band_three n (by omega) h'

theorem first_1024 (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 1024) : InSquare n :=
  first_10000 n h (by omega)


/-- Left endpoints of the fourteen dyadic bands in the manuscript's first sieve. -/
def initialBandStart (j : ℕ) : ℕ := 300000 * 2^j

/-- The right endpoint of the local prime window of the corresponding band. -/
def initialWindowEnd (j : ℕ) : ℕ :=
  let N := initialBandStart j
  512*N + (256*512^2*N)/(N - 256*512) + 1

private theorem initial_geometry : ∀ j : Fin 14,
    0 < initialBandStart j ∧
    512 * initialBandStart j ≤ initialWindowEnd j ∧
    (2 * initialBandStart j)^2 < 67108864 * initialWindowEnd j ∧
    256 * (512 * initialBandStart j) * initialWindowEnd j ≤
      (initialBandStart j)^2 * (initialWindowEnd j - 512 * initialBandStart j) := by
  decide +kernel

private theorem global_bridge (hg : PrimeWindow 0 67108864 256)
    (n : ℕ) (hn : 80000 ≤ n) (hu : n ≤ 300000) : InSquare n := by
  have hheight : n^2 / 67108864 < 67108864 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr
      ((Nat.pow_le_pow_left hu 2).trans_lt (by decide))
  obtain ⟨p,hp,hlo,hup⟩ := hg (n^2/67108864) (Nat.zero_le _) hheight
  apply inSquare_of_primeWindow hp hg (by simp)
  · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : 0 < 67108864)).mp hlo
  · have hm : p*67108864 ≤ n^2 + 256*67108864 := by
      calc
        _ ≤ (n^2/67108864 + 256)*67108864 := Nat.mul_le_mul_right _ hup
        _ = (n^2/67108864)*67108864 + 256*67108864 := Nat.add_mul ..
        _ ≤ n^2 + 256*67108864 := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have hs : n^2 ≤ 300000*n := by simpa [pow_two] using Nat.mul_le_mul_right n hu
    omega

/-- Conditional reduction of the full initial range of `verify_initial.cpp`.
The analytic-free endpoint checks are closed in Lean. The premises are the
global prime-gap window and the fourteen local prime-gap windows themselves. -/
theorem initial_range_of_primeWindows
    (hg : PrimeWindow 0 67108864 256)
    (hw : ∀ j : Fin 14, PrimeWindow (512*initialBandStart j) (initialWindowEnd j) 512)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4915200000) : InSquare n := by
  have bands (j : ℕ) (hj : j ≤ 14) : ∀ m, 1 ≤ m → m ≤ initialBandStart j → InSquare m := by
    induction j with
    | zero =>
      intro m hm hbound
      change m ≤ 300000 at hbound
      by_cases h : m ≤ 80000
      · exact first_80000 m hm h
      · exact global_bridge hg m (by omega) hbound
    | succ j ih =>
      intro m hm hbound
      by_cases hc : m ≤ initialBandStart j
      · exact ih (by omega) m hm hc
      · let i : Fin 14 := ⟨j, by omega⟩
        obtain ⟨hN,hab,hmax,hwide⟩ := initial_geometry i
        apply dyadic_of_primeWindows (N := initialBandStart j) hg (hw i) hN (by decide) hab hmax hwide
        · omega
        · simpa [initialBandStart, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbound
  exact bands 14 (by decide) n hn hu

#print axioms first_80000
#print axioms initial_range_of_primeWindows

end LegendreP2.FiniteCheck
